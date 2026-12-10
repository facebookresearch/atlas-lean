# JQTheorem1 Lower

Lower-approximation target proposition for the `IsBayesOptimalCandidate` class: for every `ε
> 0`, there exist a finite independent regular instance `μ`, a positive upper bound `A > 0` on
anonymous-pricing revenue (`apRevenueAt μ p ≤ A` for all `p ≥ 0`), and a mechanism `M`
satisfying `M.IsBayesOptimalCandidate μ` with `(AnonymousPricingConstant.cStar - ε) * A ≤
M.revenue μ`. Note that `0 < A` bounds `apRevenueAt μ` above and does not itself assert a price
with strictly positive anonymous-pricing revenue.
