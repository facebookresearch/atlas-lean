# Revenue at most four times the anonymous-pricing benchmark, with integrable payment slices

For finitely many independent value laws `ν i`, probability laws on `[0, ∞)` with concave raw
quantile-revenue curves on `(0, 1]` (`IsRegular`), consider a mechanism with a measurable allocation
rule `p` that is ex post feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments
`x` that are jointly integrable under `Measure.pi ν`, interim rules that are incentive compatible
for all types and reports in `[0, ∞)`, and nonnegative interim utility at type `0`. In addition, the
payment slice `t ↦ x (update t i s) i` is integrable at every report `s ≥ 0`, so the interim payment
at every legal report is the expected payment and `hIC`, `hIR` are the Bayesian incentive and
participation constraints. Then the expected revenue of the mechanism is at most four times the
anonymous-pricing benchmark, the real supremum of the expected receipts of the nonnegative common
prices (a least upper bound, since that set is bounded above; it need not be attained).

## Sources

- Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing” (arXiv:1507.02615v1), Theorem 1.1: for independent regular values, the worst-case ratio of ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which the authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction revenue is at most that factor times optimal anonymous-pricing revenue. Their worst cases are triangular distributions with an atom at the top value, and they do not claim the factor is sharp for the optimal auction against anonymous pricing. The result here is a coarser factor four.
