# The $j$-invariant of an elliptic Weierstrass curve

Let $R$ be a commutative ring. For the Weierstrass equation $W$ over $R$ given by

$$
y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6,
$$

put $b_2=a_1^2+4a_2$, $b_4=2a_4+a_1a_3$, $b_6=a_3^2+4a_6$ and

$$
b_8=a_1^2a_6+4a_2a_6-a_1a_3a_4+a_2a_3^2-a_4^2.
$$

Set $c_4=b_2^2-24b_4$ and $\Delta=-b_2^2b_8-8b_4^3-27b_6^2+9b_2b_4b_6$. When $W$ is elliptic, meaning that $\Delta$ is a unit of $R$, its **$j$-invariant** is $j(W)=\Delta^{-1}c_4^3\in R$.

## Sources

- Mathlib, [`WeierstrassCurve.j`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean#L365-L389) and the [coefficient definitions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean#L100-L132).
