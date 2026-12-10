# The optimal revenue equals Myerson's expected payments

Let values be i.i.d. with a
density `f` that is continuous and positive on `[0, h]`, `h > 0`, with `∫_0^h f = 1`, and let the
virtual value be nondecreasing on `[0, h]`. Then the supremum `optimalRevenue n f h` of the
expected revenues of the admissible mechanisms equals the expected payments of Myerson's
virtual-score auction. This theorem states only the equality. That the auction is itself
admissible, so that the supremum is attained, is `SingleItemOptimalAuction.isFeasibleBICIR_optimal`
combined with the reverse implication of `isAdmissible_iff_isFeasibleBICIR`.
