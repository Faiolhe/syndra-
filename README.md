# Syndra API

Este pacote executa o backend Python do Syndra. O frontend estático fica separado; configure-o para usar o endereço público desta API.

## Executar localmente

Requer Python 3.10 ou superior.

```powershell
py -m venv .venv
.\.venv\Scripts\Activate.ps1
pip install -r requirements.txt
uvicorn v4:app --host 127.0.0.1 --port 8000
```

Verifique se a API está ativa em `http://127.0.0.1:8000/api/health`. A documentação interativa fica em `/docs`.

## Publicar em um servidor

Envie os arquivos desta pasta ao servidor e instale as dependências:

```sh
pip install -r requirements.txt
```

Inicie com:

```sh
uvicorn v4:app --host 0.0.0.0 --port "${PORT:-8000}"
```

O `Procfile` contém esse comando para plataformas que o suportam. Configure o proxy reverso para encaminhar `/api/*` ao processo Python. O backend também retorna a interface embutida na rota `/`, mas o site estático pode ser servido separadamente.

As origens `https://kfsa.store` e `https://syra.cloud` já estão autorizadas pelo CORS no código. Configure HTTPS no proxy e aponte o frontend para o endereço HTTPS público do backend nas configurações de API do Syndra.

Downloads e biblioteca são gravados em `Syndra_Download` ao lado de `v4.py`. Use armazenamento persistente no servidor se precisar mantê-los após reinicializações ou recriações do serviço.

## Observação

`v4.py` foi copiado sem alterações para permitir uma publicação independente. A extração do backend em módulos menores pode ser feita depois, como uma refatoração separada.
