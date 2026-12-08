# Ex ante relaxation versus anonymous pricing, with `ρ`

Let finitely many bidders `i` have
densities `f i` that are continuous and positive on `[a i, b i]`, with `0 ≤ a i < b i` and
`∫_{a i}^{b i} f i = 1`, and revenue curves `R i` (`IsDensityRevenueCurve`) that are concave on
`[0, 1]`, that is, regular bidders. If `M` bounds the anonymous pricing revenue
`p (1 - ∏ i, (1 - saleProb (f i) (a i) (b i) p))` at every positive price `p`, then
`exAnteRevenue R ≤ alaeiRho * M`.

`exAnteRevenue R` is the ex ante relaxation, the supremum of `∑ i, R i (q i)` over ex ante
feasible `q` for these fixed revenue curves, not the objective at one vector `q`, and
`p (1 - ∏ i, (1 - saleProb (f i) (a i) (b i) p))` is the expected revenue of posting the price `p`
to independent bidders with these densities. This transfers the upper bound to this class of
regular densities, a subclass of the source's regular distributions; it proves no converse.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (upper bound) with Lemma 3.1, for this class of densities.
