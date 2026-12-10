# Lemma 9 with a special buyer

Take `n` independent ordinary buyers with
laws `valueLaw (r i)`. Each curve is continuous and concave on `[0,1]`, starts nonnegative,
and is linear from its positive knot at `0 < a i < 1` to `(1,0)`. Add an independent buyer
with probability law `μ₀` satisfying `Pr[V₀ < p] = p / (p + r₀)` for `p ∈ (0, V]`, `r₀ ≥ 0`.
If `r₀ > 0` or there is
at least one ordinary buyer, the expected receipt of the common posted price is strictly increasing
on `(0, V]` for every `V` at most every cutoff price `r i (a i) / a i`. For `r₀ = 0` the hypothesis
on `μ₀` gives probability `1` below each price in that interval. If `V ≤ 0`, the condition and
the strict monotonicity assertion are both vacuous.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Lemma 9 (proof in Appendix C.2). With its special equal-revenue buyer and ordinary monopoly prices `vᵢ`, the paper states strict increase for `1 < p < minᵢ vᵢ`. The paper takes the ordinary knots to be monopoly quantiles. Here the mixed-family comparison holds for `0 < p ≤ V`, including the cutoff, under the stated local CDF and linear-tail hypotheses.
