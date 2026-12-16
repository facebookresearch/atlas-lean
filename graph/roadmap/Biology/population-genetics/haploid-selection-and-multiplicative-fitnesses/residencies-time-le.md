# The residency computation for interacting trajectories has declared cost at most $3 n + 2$

For every list of $n$ births, the residency computation has declared cost at most $3 n + 2$ under
its cost model: one unit per birth, per forward move and per removed residency.

The cost model is chosen here, and the bound $3 n + 2$ is derived here.

Source's version: the proof of Theorem 3.3 states that Algorithm 1 has runtime $O(n)$, since both of
its searches pass each half-line at most once.

## Sources

- Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, proof of Theorem 3.3 (Section 4.2); numbering of arXiv:2502.11561v4 (the version read).
