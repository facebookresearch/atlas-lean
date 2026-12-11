# Slope functions of interacting trajectories at declared cost at most $C (k + 1)(n + 1)$

There is a constant $C$ such that, for every $k$ and every ordered non-degenerate list $\beta$ of
$n$ births whose initial slopes are integers in $\{1, \ldots, k\}$: computing all slope functions
has declared cost at most $C (k + 1)(n + 1)$ under its cost model (one unit per birth, per forward
move and per removed residency of the residency computation, and per pointer move and per visited
residency of the slope walks); and for every $i \le n$ and $s \ge 0$, the slope that the $i$-th
breakpoint list records at $s$ is the right slope $v_i(s)$.

The source does not prove the cost or the correctness of this walk; the algorithm of its Section 5.2
works differently.

Source's version: Corollary 3.4 states that, for any finite, nondegenerate, ordered input of size
$n$ with every initial slope in $\{1, \ldots, k\}$, the slope functions can be computed by a
deterministic algorithm of runtime $O(kn)$.

## Sources

- Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Corollary 3.4 and its proof (Section 4.3); numbering of arXiv:2502.11561v4 (the version read).
