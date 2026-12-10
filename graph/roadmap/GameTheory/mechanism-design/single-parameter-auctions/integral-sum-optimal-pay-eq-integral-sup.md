# The optimal revenue is the prophet's expected prize

With at least one bidder, under
independent values with continuous, strictly positive densities `f i` of mass one on `[0, h i]`,
`h i > 0`, and nondecreasing virtual values on the supports (regularity), the expected revenue of
Myerson's virtual-score auction, which is the optimal expected revenue
(`integral_sum_pay_le_optimal`), equals `E[maxᵢ φᵢ(vᵢ)⁺]` (Roughgarden, CS364A, Lecture 6, §3).
Without regularity the optimal auction irons the virtual values, and `E[maxᵢ φᵢ(vᵢ)⁺]` can exceed
the optimal revenue.
