# Monotonicity under deleting a position

**Monotonicity under deleting a position** (Cordonnier and Lafond, Proposition 1). For every
cost function $f$, all copy-number profiles $u$ and $v$ of dimension $n + 1$ and every position
$i$, deleting position $i$ from both profiles does not increase the distance:
$d_f(u, v) \ge d_f(u - \{i\}, v - \{i\})$, where
$u - \{i\} = (u_0, \dots, u_{i-1}, u_{i+1}, \dots, u_n)$ (`Fin.removeNth`). Both sides may be
$\infty$; no hypothesis on $f$ is needed.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Proposition 1, https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
