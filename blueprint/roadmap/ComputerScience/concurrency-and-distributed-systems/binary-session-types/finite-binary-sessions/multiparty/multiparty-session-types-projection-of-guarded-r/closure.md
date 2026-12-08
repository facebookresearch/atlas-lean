# Closure

Worklist closure under `next`: only previously unseen nodes are expanded; each unseen
node popped from the worklist is recorded once and its successors are pushed. Nodes already
in the initial `seen` list are trusted and skipped. `fuel` bounds the steps.
