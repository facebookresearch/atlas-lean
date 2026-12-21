# Is Greatest prefix Score

For `n` reads with nonempty covered rows, `m` sites and errors in `[0,1)`, for any `k`
and `σ ⊆ separator D k`, the anchored message is the **attained greatest** prefix log-score
among allele sequences with `h 0 = false` and read-origin sets restricting to `σ` there.
This includes `k = 0`, `k > m` (zero extra site scores) and impossible data (`⊥`).
Derived here by induction from Kuleshov (2014), §4.3, Lemma 1 and Eq. (1).
