# Tri Price Rev

Anonymous pricing revenue of a triangular instance at price `p`:
`triPriceRev v q p = p (1 - ∏ i, (1 - triSale (v i) (q i) p))`. For `v i ≥ 0`, `0 ≤ q i ≤ 1` and
a positive price `p` it is the expected revenue of posting `p` to independent bidders
`Tri(v i, q i)` (eq. (5) of the author version of Alaei et al., 2019).
