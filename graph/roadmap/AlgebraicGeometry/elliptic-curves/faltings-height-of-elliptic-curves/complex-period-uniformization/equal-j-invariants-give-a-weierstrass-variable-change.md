# Equal j-invariants give a variable change over a separably closed field

Let $F$ be a separably closed field and $W,W'$ Weierstrass equations over $F$ with nonzero discriminants. If $j(W)=j(W')$, there exists an admissible variable change $C=(u,r,s,t)$ over $F$ with $C\cdot W=W'$. Here $j$ is the Weierstrass invariant $c_4^3/\Delta$, and the substitution is $x=u^2x'+r$, $y=u^3y'+u^2sx'+t$ with $u\in F^\times$ and $r,s,t\in F$. There is no restriction on the characteristic or on the common invariant.

## Sources

- Mathlib, [`WeierstrassCurve.exists_variableChange_of_j_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/IsomOfJ.lean#L326-L334), `Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ`.
