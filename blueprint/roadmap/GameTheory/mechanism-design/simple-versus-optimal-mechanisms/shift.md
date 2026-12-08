# The shifted curve

`shift r a z` removes the quantiles `[0, z]` from `r` and tailors the
rest at `a - z`. When `r` is concave on `[0, 1]` and nondecreasing on `[0, a]`, `a < 1` and
`0 ≤ z ≤ a`, it is `r(q + z) - r(z)` on `[0, a - z]` and the chord from `(a - z, r(a) - r(z))` to
`(1, 0)` after (`shift_eq_of_le`, `shift_eq_of_ge`).

In the paper this curve is buyer `i`'s, `a = qᵢ` is its monopoly quantile and `z = zᵢ` is the
cut chosen by Algorithm 4 (the definition of the transformed curve `r̄ᵢ`, Figure 8). Here `a` and
`z` are any numbers meeting the hypotheses, so `a` need not be a monopoly quantile.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Algorithm 4, the definition of the transformed curve `r̄ᵢ` (Figure 8).
