# Realising a given j-invariant over the base field

Let $F$ be a field with decidable equality, so that equality of two elements can be tested, and let $j∈F$. Let $E_j$ be the model defined as follows. If $j = 0$, it is $y^2 = x^3 + x$ when $3 = 0$ in $F$, and $y^2 + y = x^3$ otherwise. If $j ≠ 0$ and $j = 1728$, it is $y^2 = x^3 + x$. Otherwise it is $y^2 + (j - 1728)xy = x^3 - 36(j - 1728)^3x - (j - 1728)^5$. Then $E_j$ has nonzero discriminant $Δ$, and its $j$-invariant $c_4^3/Δ$ equals $j$.

Source: Mathlib, [`WeierstrassCurve.ofJ_j`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/ModelsWithJ.lean#L183 "WeierstrassCurve.ofJ_j").
