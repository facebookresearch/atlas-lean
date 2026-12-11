# Abstract combination

Let the laws `ν i` be regular probability laws on `[0, ∞)` and take
reserves `0 ≤ r i` with `quantilePrice (ν i) 1 ≤ r i`. Let each weight `g i` be integrable for
`quantileLaw` and satisfy, at `quantileLaw`-almost every quantile `q`:
`rightSlope (R i) q ≤ g i q`; `r i ≤ quantilePrice (ν i) q → 0 ≤ g i q`;
`0 < g i q → r i ≤ quantilePrice (ν i) q`; and `g i q ≤ quantilePrice (ν i) q`.
Let `e i` bound how much `g i` overstates bidder `i`'s virtual surplus in the eager auction
(`he`). For a comparator mechanism `(p, x)` with measurable allocations in `[0, 1]`, total
allocation at most `1`, integrable payments `x · i`, and the per-bidder upper bound `hupper`, its
expected revenue satisfies `∫ ∑ᵢ xᵢ ≤ 2 · eagerReserveRevenue (Measure.pi ν) r + ∑ᵢ e i`.
