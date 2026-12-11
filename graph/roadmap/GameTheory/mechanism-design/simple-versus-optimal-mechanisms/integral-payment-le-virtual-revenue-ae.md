# Payment is at most virtual revenue, truthfulness at almost every type

Let `μ` be a
probability law with `μ (Iio 0) = 0` whose revenue curve `R = revenueCurve μ`,
`R q = q · quantilePrice μ q`, is concave on `(0, 1]`. Suppose that at `μ`-almost every true type
`t` truthful reporting is at least as good as every report `s ≥ 0` (reports off the support
included), the truthful utility is nonnegative and `Q t ∈ [0, 1]`; that `P` is integrable under
`μ`; and that the allocation cap `M ≥ 0` satisfies `Q t ≤ M` at almost every type `t`. Then
`∫ P dμ ≤ r₀ · M + ∫_{(0, 1]} R'(q) Q(quantilePrice μ q) dq`.
Here `r₀ = limitAtZero R`, which under these hypotheses is the right limit of `R` at zero
(`tendsto_limitAtZero`), not the assigned value `R 0 = 0`, and `R' = rightSlope R` is the right
slope of `R`. The every-report condition includes deviations to nonnegative reports in a null
set; comparing only reports within the full-measure carrier is weaker.

## Sources

- R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, proof of Lemma 3, equation (4.12). This is the seller's expected-utility formula with the continuous densities of §2; the private-values case with zero seller value motivates the payment bound. The paper does not state this bound for raw-regular laws with atoms or unbounded support.
