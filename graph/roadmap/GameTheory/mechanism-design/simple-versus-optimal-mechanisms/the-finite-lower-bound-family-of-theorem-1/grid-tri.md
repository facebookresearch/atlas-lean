# Grid buyers

For a real `W` and a list of reals `[v₁, …, vₘ]`, `gridTri W [v₁, …, vₘ]` is
the list of pairs `(vₖ, qₖ)` with `qₖ = (Rgap vₖ - Wₖ) / (vₖ + Rgap vₖ - Wₖ)`, where `W₁ = W` and
`Wₖ₊₁ = Rgap vₖ`: each point starts from the previous point's value of `Rgap`. When `vₖ > 0` and
`Rgap vₖ ≥ Wₖ` the pair is the triangular law `TRI(vₖ, qₖ)` (`valid_gridTri_cons`), with
`vₖ qₖ / (1 - qₖ) = Rgap vₖ - Wₖ`; otherwise it is only a pair of reals.
