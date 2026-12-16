# Upper bound for a sorted instance (Lemma 3.2 with Lemmas 3.3–3.7)

Let `n` be a natural
number and `w r q : ℕ → ℝ` with, for all indices below `n`: values `w` nonincreasing
(`w k ≤ w i` for `i ≤ k < n`), revenues `0 ≤ r i ≤ 1`, capacities `q i ≥ 0` and
`r i ≤ w i * q i`; let `∑_{i < n} q i ≤ 1`; and let every index `k < n` with `w k > 1` satisfy the
logarithmic price constraint `∑_{i = 0}^{k} log (1 + r i / w k) ≤ log (w k / (w k - 1))`. Then
`∑_{i < n} r i ≤ alaeiRho = 1 + V(p*)`.

The prices are the values `w k > 1`; the agents of value at most `1` enter only through
`r i ≤ w i * q i ≤ q i`. If total revenue is at most `1`, the claim follows from `1 ≤ alaeiRho`.
Otherwise let `j` be the first index where the inclusive prefix exceeds `1`. The proof sets aside
`1` using all earlier revenues and `δ = 1 - ∑_{i < j} r i` from index `j`; `r j - δ > 0` remains.
It applies `relaxed_sum_le` to the residual high-value prefix and bounds the rest by capacity. The
capacity hypotheses are needed: for an integer `n > alaeiRho`, `w i = r i = q i = 1` satisfies
all other hypotheses and has `∑ r i = n`.

The values are not assumed nonnegative: a negative `w i` is allowed, and then
`0 ≤ r i ≤ w i q i` with `q i ≥ 0` forces both `r i = 0` and `q i = 0`. In
the source the values are the decreasingly sorted `v̄ᵢ ≥ 0` of a feasible point of (P3), with
`r i = v̄ᵢ q̄ᵢ ≤ 1`, and the hypothesis is the second relaxation of the price constraint (P3.1),
with the factors `1 - q̄ᵢ` dropped.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, §3, Lemma 3.2 and its proof in the appendix.
