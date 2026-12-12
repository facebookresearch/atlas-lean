# Distribution-function bound with integrable report slices

Let finitely many independent bidders have nonnegative values with probability laws `ν i`.
Each raw revenue curve `R_i = revenueCurve (ν i)` is concave on `(0, 1]`. The allocation
coordinates are measurable, in `[0, 1]`, and sum to at most one at every profile. Each bidder's
payment is integrable under the product law. For each bidder and almost every true type,
truthful utility is nonnegative and no report `s ≥ 0` earns more utility.
Assume also that each payment slice is integrable at every nonnegative report. Its interim
payment is then an actual expectation at every such report.
Write `r_i` for the right limit of `R_i` at zero and `D_i(z)` for the probability that
its right slope at a uniform quantile in `(0, 1]` is at most `z`. Expected total payment is
at most `∑ i, r_i + ∫_{(0, ∞)} (1 - ∏ i, D_i(z)) dz`.

This bound holds for each mechanism with the stated hypotheses; it does not identify the optimal
revenue.

## Sources

- R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, the proof of Lemma 3, equation (4.12), and §5. Equation (4.12) gives the seller's expected utility for continuous positive densities on bounded intervals, with the seller's retention value and the bidders' revision effects in its general expression; with independent private values and seller value zero it motivates writing payments as virtual surplus minus the lowest types' utilities, and §5 maximizes the virtual surplus pointwise over allocations with `∑ i, p_i ≤ 1`. The paper does not state the endpoint terms `r_i` or this bound for laws with atoms or unbounded support. The closed form `D_i(z)` follows the product of closed distribution functions in Jin, Lu, Tang and Xiao (arXiv:1804.00480v2, Appendix B), credited only for that comparison.
