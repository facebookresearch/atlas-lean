# The lower bound on legal traces

Let $k \ge 1$ and let $A$ be a deterministic online
pager with cache size $k$ on the $k + 1$ pages $0, \dots, k$ whose every step is a legal
transition of the cache system with capacity $k$ for the requested page. For every state $q$,
all natural numbers $c$ and $d$ with $c < k d$ and every natural number $b$, there are a request
sequence $\sigma$ and a legal trace from the cache of $q$ to the cache that $A$ reaches on
$\sigma$, serving exactly $\sigma$, whose number $a$ of misses satisfies $c m + b < d a$, where
$m$ is the number of misses of the furthest-in-future manager with capacity $k$ serving
$\sigma$ from the empty cache.
