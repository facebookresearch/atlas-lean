# The residency computation for interacting trajectories is correct

For an ordered input list
$\beta$ of size $n$: for every $s \ge 0$, the lookup at $s$ of the residency array is the resident
type $\varrho(s)$; and for every $m \le n$, the line of the half-line with index $m$ of the
half-line array is the continued line $\ell_m$.

The source states this for non-degenerate ordered inputs; here every ordered input is covered
(derived here).

## Sources

- Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, proof of Theorem 3.3 and Algorithm 1; numbering of arXiv:2502.11561v4 (the version read).
