# Monoidal natural transformations

Let $F,G:C\to D$ be lax monoidal functors and $t:F\to G$ a natural transformation. Write $I_C,I_D$ for the tensor units, $e_F:I_D\to F(I_C)$ and $e_G:I_D\to G(I_C)$ for the unit comparisons, and $\mu^F,\mu^G$ for the tensor comparisons. The transformation is monoidal when $t_{I_C}\circ e_F=e_G$ and $t_{X\otimes Y}\circ\mu^F_{X,Y}=\mu^G_{X,Y}\circ(t_X\otimes t_Y)$ for all objects $X,Y$ of $C$.

Source: Mathlib, [`CategoryTheory.NatTrans.IsMonoidal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/NaturalTransformation.lean#L45 "CategoryTheory.NatTrans.IsMonoidal").
