# Exists serves cost le length mul height

Serving each request by a root-to-key path gives a plan that leaves the initial tree
unchanged and costs at most `requests.length * start.tree.height`, with unit charges included.
