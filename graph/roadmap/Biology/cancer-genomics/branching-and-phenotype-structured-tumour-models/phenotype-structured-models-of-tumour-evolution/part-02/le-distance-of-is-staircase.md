# Staircase lower bound

**Staircase lower bound** (Cordonnier and Lafond, Lemma 1). Let $f$ be a unit-cost function and
let $u$ and $v$ be copy-number profiles of the same dimension, $v$ without null positions. If the
difference vector $w = u - v$ has a staircase $[a, b]$, that is $0 < w_a < w_{a+1} < \dots < w_b$,
of length $k = b - a + 1$, then $d_f(u, v) \ge k$. The source also assumes that $u$ has no null
position; when $u$ has one, no sequence transforms $u$ into $v$ and $d_f(u, v) = \infty$.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Lemma 1, https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
