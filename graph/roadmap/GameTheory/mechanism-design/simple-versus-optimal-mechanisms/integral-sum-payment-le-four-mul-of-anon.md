# Revenue at most four times any bound on anonymous receipts, compact densities

For finitely
many independent values, bidder `i`'s value having a continuous positive density `f i` on
`[a i, b i]` with `0 ≤ a i < b i` and `∫ f i = 1`, let each `R i` be a density revenue curve of
`f i` (`R i (S v) = v * S v` at every price `v ∈ [a i, b i]`, `S v` the sale probability) that is
concave on `[0, 1]`. Consider a mechanism with a measurable allocation rule `p` that is ex post
feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are jointly
integrable under the product law, interim rules that are incentive compatible for all types and
reports in `[a i, b i]`, and nonnegative interim utility at the lowest type `a i`. The interim
payment at a report is the Bochner integral of its payment slice, `0` by convention where that slice
is not integrable, so `hIC` and `hIR` constrain that value at such reports. If `A` bounds the
expected receipt of every nonnegative common price, the expected revenue of the mechanism is at most
`4 * A`. It is the compact-density instance of
`integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_support`, with carriers `[a i, b i]`.

## Sources

- Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing” (arXiv:1507.02615v1), Theorem 1.1, as background: for independent regular values, the worst-case ratio of ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which the authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction revenue is at most that factor times optimal anonymous-pricing revenue and does not claim the factor is sharp there. The result here is a coarser factor four for compact positive densities; neither `e` nor any sharpness is formalized.
