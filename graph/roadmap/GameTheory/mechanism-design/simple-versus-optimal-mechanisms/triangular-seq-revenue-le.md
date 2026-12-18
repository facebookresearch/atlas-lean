# Theorem 1, upper bound, triangular form

Let `L` be a `Valid` list of pairs `(v, q)`
(`v ≥ 0`, `0 ≤ q ≤ 1`). If `triAP L x ≤ 1` for all `x > 0`, then `seqRevenueList L ≤ cStar`.
The formula visits the pairs in list order and offers each top `v` with acceptance weight `q`.
For a positive triangular top the weight is its mass. When `v = 0`, `Valid` still allows any `q`,
but an actual nonnegative buyer accepts price zero with probability one. The theorem bounds the
list formula even for those numerical inputs. The proof sorts by value.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Theorem 1 (upper bound), Sections 3.1–3.2.
