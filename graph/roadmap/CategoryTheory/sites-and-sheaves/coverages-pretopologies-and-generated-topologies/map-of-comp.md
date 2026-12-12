# Coverages, pretopologies and generated topologies

For `F : C ⥤ D`, a presieve `R` on `X : C` and `P : Dᵒᵖ ⥤ Type w`,
`R.IsSheafFor (F.op ⋙ P)` implies `(R.map F).IsSheafFor P`: every compatible family for
`R.map F` and `P` has a unique amalgamation in `P.obj (op (F.obj X))`. No pullbacks or
preservation of pullbacks are assumed; the converse implication is not asserted.
