# The rank of a finite flat morphism locally of finite presentation is locally constant

Let $f \colon X \to Y$ be a finite flat morphism of schemes that is locally of finite
presentation. For $y \in Y$, write $\operatorname{rk}_y(f)$ for the rank of the stalk
$(f_*\mathcal{O}_X)_y$ as a module over $\mathcal{O}_{Y,y}$ (`Scheme.Hom.finrank`). Then
$y \mapsto \operatorname{rk}_y(f)$ is locally constant on $Y$: every point of $Y$ has an open
neighbourhood on which the rank does not change.

Source: Mathlib, [`AlgebraicGeometry.Scheme.Hom.isLocallyConstant_finrank`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/FlatRank.lean#L232 "AlgebraicGeometry.Scheme.Hom.isLocallyConstant_finrank").
