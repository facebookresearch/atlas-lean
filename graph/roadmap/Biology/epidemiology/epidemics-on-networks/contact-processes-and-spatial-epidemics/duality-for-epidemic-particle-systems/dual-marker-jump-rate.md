# Dual Marker Jump Rate

The jump rate `s → s'` of the dual marker chain from `s = (b, m)`: the sum of
`cpFlipRate λ b x` over the sites `x` with `s' = (flip b x, 0)`, of `𝒟 b_x (1 - b_{x+1})` over
the bonds `(x, x + 1)` with `s' = (move b x (x + 1), 0)` and of `𝒟 b_{x+1} (1 - b_x)` over the
bonds with `s' = (move b (x + 1) x, 0)`, plus `(α + γ) b_1` if `s'` is `b` with site `1` emptied
and marker `1`, plus `(β + δ) b_N` if `s'` is `b` with site `N` emptied and marker `2`.
