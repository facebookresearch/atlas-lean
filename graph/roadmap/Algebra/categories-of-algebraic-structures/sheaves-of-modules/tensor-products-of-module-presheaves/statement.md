# Tensor products of module presheaves — definition

Fix a category $C$, a presheaf of commutative rings $R$ on $C$, and two presheaves $M,N$ of $R$-modules. The ring and module carriers lie in the same universe $u$. At each object $U$, their tensor has value $M(U)\otimes_{R(U)}N(U)$. Along an arrow $V\to U$, it restricts a pure tensor by restricting its two factors and tensoring them over $R(V)$.

Source: Mathlib, [`PresheafOfModulesOfCommRing.Monoidal.tensorObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Presheaf/Monoidal.lean#L91 "PresheafOfModulesOfCommRing.Monoidal.tensorObj").
