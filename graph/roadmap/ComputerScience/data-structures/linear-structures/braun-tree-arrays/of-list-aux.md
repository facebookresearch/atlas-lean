# Of List Aux

Compute `numNodes t` once, then call `adds xs (numNodes t) t`. If `t`
is Braun, the resulting list is `list t ++ xs`. `adds` carries the
growing index forward, so this costs one `update1` per element rather
than a fresh `numNodes` traversal per element.
