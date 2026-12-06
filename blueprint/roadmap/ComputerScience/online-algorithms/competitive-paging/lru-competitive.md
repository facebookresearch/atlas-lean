# LRU is $k$-competitive against the offline optimum

Let $k \ge 1$, and let $c$ and $c_0$
be legal caches with capacity $k$, chosen independently. For every request sequence $\sigma$,
the trace that LRU with capacity $k$ emits when serving $\sigma$ from $c$ is a legal trace of
the cache system with capacity $k$ that serves exactly $\sigma$, and its number of misses is at
most $k m + k$, where $m$ is the number of misses of the furthest-in-future manager with
capacity $k$ serving $\sigma$ from $c_0$.
