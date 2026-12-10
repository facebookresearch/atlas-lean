# The relaxed program (P4)–(P6)

Let `m` be a natural number and `r v q : ℕ → ℝ`. Suppose
that for every `k < m`: `r k ≥ 0`, `v k > 1`, `r k ≤ v k * q k`, and the prefix constraint
`∑_{i = 0}^{k} log (1 + r i) ≤ R (v k)` holds; and suppose `∑_{k < m} q k ≤ 1`. Then
`∑_{k < m} r k ≤ R alaeiThreshold - 1 + ∑_{k < m} q k`, so in particular
`∑_{k < m} r k ≤ V(p*)` with `p* = Q⁻¹(1) = alaeiThreshold`.

Nothing is assumed about the indices `k ≥ m`, and the values `v k` need not be sorted. The
source's program (P4) has the variables `v̄ₖ q̄ₖ` in place of `r k`, indices `2, …, n` in place of
`0, …, m - 1`, the constraints (P4.1), the values in decreasing order, and the objective
`1 + ∑ v̄ₖ q̄ₖ`; its Lemma 3.3 makes (P4.1) tight, and Lemmas 3.6 and 3.7 bound (P5) by the value
`1 + V(p*)` of (P6). Here the sum excludes the leading unit. The total-capacity bound is `∑ q ≤ 1`.
The proof uses `r k ≤ v k q k` but not the source's formula (8) for each canonical `q̄ₖ`; it assumes
neither sorting nor tight constraints. Instead each agent is compared with its level price
directly. For `m = 0` the bound reads `0 ≤ V(p*) - 1`, which holds because `V(p*) ≥ 1`.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, §3, programs (P4)–(P6), Lemmas 3.3, 3.6 and 3.7.
