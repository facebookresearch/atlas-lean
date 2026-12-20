# Roos codegeneracy π

For `i : Fin (n + 1)` and an `n`-chain `F` in `Iᵒᵖ`, the `F`-projection
of the `i`-th codegeneracy is the projection to `σᵢ F`, followed by the unopped
endpoint action:
`(roosCosimplicial M).map (SimplexCategory.σ i) ≫ roosπ M F =
roosπ M ((nerve Iᵒᵖ).σ i F) ≫ M.map ((degeneracyLeftHom i F).unop)`.
