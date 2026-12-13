# Roos Complex d π

For an `(n + 1)`-chain `F` in `Iᵒᵖ`, the differential followed by its
projection is the alternating sum over `i : Fin (n + 2)` of the projection to `δᵢ F`
followed by `M.map ((faceLeftHom i F).unop)`:
`(roosComplex M).d n (n + 1) ≫ roosπ M F =
∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
(roosπ M ((nerve Iᵒᵖ).δ i F) ≫ M.map ((faceLeftHom i F).unop))`.
