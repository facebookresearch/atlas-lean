# Encoding of the binary CSP of a graph

For a natural number $n$ and a list $es$ of pairs
of natural numbers, the canonical encoding of the binary CSP of $n$ and $es$ is $n$ copies of the
domain block, then $\mathrm{false}$, then, for each pair $(u, v)$ of $es$ in order, the
self-delimiting frame of the canonical encoding of the constraint $(u, v, R)$, where $R$ is the
relation of the edge constraint of $u$ and $v$.
