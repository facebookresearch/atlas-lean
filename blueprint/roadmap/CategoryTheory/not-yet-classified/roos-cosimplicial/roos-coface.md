# Roos coface π

For `i : Fin (n + 2)` and an `(n + 1)`-chain `F` in `Iᵒᵖ`, the `F`-projection
of the `i`-th coface is the projection to the chain with vertex `i` deleted, followed by
`M.map ((faceLeftHom i F).unop)`:
`(roosCosimplicial M).map (SimplexCategory.δ i) ≫ roosπ M F =
roosπ M ((nerve Iᵒᵖ).δ i F) ≫ M.map ((faceLeftHom i F).unop)`.
