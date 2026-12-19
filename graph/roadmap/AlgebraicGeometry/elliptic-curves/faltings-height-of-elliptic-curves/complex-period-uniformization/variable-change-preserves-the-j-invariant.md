# Invariance of the j-invariant under a Weierstrass variable change

Let $R$ be a commutative ring, $W$ a Weierstrass equation over $R$ with unit discriminant and $C=(u,r,s,t)$ an admissible variable change, with $u\in R^\times$ and $r,s,t\in R$. Write $C\cdot W$ for the equation obtained using the substitution $x=u^2x'+r$, $y=u^3y'+u^2sx'+t$. For the Weierstrass invariant $j=c_4^3/\Delta$, where $c_4$ is the weight-four invariant and $\Delta$ the discriminant,

$$
j(C\cdot W)=j(W).
$$

## Sources

- Mathlib, [`WeierstrassCurve.variableChange_j`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/VariableChange.lean#L245-L248), `Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange`.
