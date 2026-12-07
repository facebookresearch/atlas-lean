# Ola Vector

The **OLA vector** of `T` under `σ` (Algorithm 1 of the source): coordinate `0`
is `0` and coordinate `1` is `1`; for `j ≥ 2`, adjoin `σ⁻¹(j)` to
`T|{ρ, σ⁻¹(0), …, σ⁻¹(j - 1)}` and record the label of the sibling `s_j` of
`σ⁻¹(j)`: the rank of `s_j` when it is a leaf, and `-(creation step)` of `s_j`
when it is an interior vertex. An interior vertex `.node l r` first appears once
both of its child subtrees contain an adjoined leaf, so its creation step is the
larger of the two children's least ranks, `max (minRank l σ) (minRank r σ)`.
Ranks are `0`-based here (`σ x : Fin n`), where the source uses `1`-based ranks, so each
label is the source's label moved one step toward zero (`σ(x) - 1` for a leaf, `-(i - 1)` for
an interior vertex): an injective relabelling, under which `olaDist` is the source's
`d^σ_OLA`.
