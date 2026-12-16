# Lower bound on the drop of `R`

For prices `1 < a ≤ b`, `(b - a) / b² ≤ R a - R b`. Both
sides are `0` when `a = b`.

The proof uses `R'(x) ≤ -1 / (x² - 1) ≤ -1 / b²` on `[a, b]` and the mean value theorem. The
hypothesis `1 < a` cannot be dropped: if `a = 1 < b`, then `R 1 = 0` by `log 0 = 0`, so the right
side is `-R b < 0`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 3(3), states `1 / p² ≤ |R'(p)|`; the drop bound here follows by the mean value theorem.
