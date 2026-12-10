# Convexity after the odds update

Let `c, d ≥ 0` and let `Y` be convex on an open set
`D` of positive
prices with `d p - c Y(p) > 0` on `D`. Then `p ↦ topOdds c d p (Y p)` is convex on `D`. With
`d = e^{-∆}`, `c = 1 - d` and `Y` the odds of a CDF `F` taking values in `(0,1)` on `D`,
the positivity condition says
`∆ < Ψ(p, F)` on `D` by `topOdds_den_pos_iff`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.4.1, Lemma 18 and Appendix G.2. The paper states a supporting-line inequality in quantile space for its diminished buyer. The claim here is convexity in price-space odds, with the open domain and denominator given.
