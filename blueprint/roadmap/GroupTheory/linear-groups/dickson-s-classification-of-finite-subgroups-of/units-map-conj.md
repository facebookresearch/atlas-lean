# Units of a conjugate subalgebra

For a subalgebra $A$ of $M_2(F)$ and
$g \in \mathrm{GL}_2(F)$, the group of units of $g A g^{-1}$ is $g A^\times g^{-1}$; here
$g A g^{-1}$ is the image of $A$ under conjugation by $g$, Mathlib's
`MulSemiringAction.toAlgEquiv F (Matrix (Fin 2) (Fin 2) F) (ConjAct.toConjAct g)`.
