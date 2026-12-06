# Evaluation Points inverse dual Iso

For `e : M ≅ N`, `v : A ⟶ M.X` and `d : A ⟶ dual R M`, the actual inverse dual restores
evaluation:
`evaluationPoints N (regular R) (v ≫ e.hom.hom) (d ≫ (dualIso e).inv) = evaluationPoints M
(regular R) v d`.
