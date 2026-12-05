# No deterministic online pager beats the ratio $k$

Let $k \ge 1$ and let $A$ be a
deterministic online pager with cache size $k$ on the $k + 1$ pages $0, \dots, k$, started in
any state $q$. For all natural numbers $c$ and $d$ with $c < k d$ and every natural number $b$,
some request sequence $\sigma$ satisfies $c m + b < d a$, where $a$ is the number of misses of
$A$ serving $\sigma$ from $q$ and $m$ is the number of misses of the furthest-in-future manager
with capacity $k$ serving $\sigma$ from the empty cache.
