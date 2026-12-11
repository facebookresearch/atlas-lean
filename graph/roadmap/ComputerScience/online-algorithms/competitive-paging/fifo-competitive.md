# FIFO is $k$-competitive against the offline optimum

Let $k \ge 1$, and let $c$ and
$c_0$ be legal caches with capacity $k$, chosen independently. For every request sequence
$\sigma$ there is a legal trace of the cache system with capacity $k$ from $c$ to the cache that
FIFO with capacity $k$ reaches from $c$ on $\sigma$; it serves exactly $\sigma$, it has as many
misses as FIFO serving $\sigma$ from $c$, and that number is at most $k m + k$, where $m$ is the
number of misses of the furthest-in-future manager with capacity $k$ serving $\sigma$ from
$c_0$.
