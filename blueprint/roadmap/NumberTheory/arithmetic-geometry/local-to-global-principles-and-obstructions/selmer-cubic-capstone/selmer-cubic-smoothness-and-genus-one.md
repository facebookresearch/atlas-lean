# Smoothness and Jacobian of Selmer's cubic

Selmer's plane cubic $C \colon 3x^3 + 4y^3 + 5z^3 = 0$ in $\mathbb{P}^2_{\mathbb{Q}}$ is a smooth projective curve of genus $1$ with good reduction at every prime $p \ge 7$, and its Jacobian is the elliptic curve $E \colon X^3 + Y^3 + 60 Z^3 = 0$ (Weierstrass form $v^2 = u^3 - 1555200$, minimal model $y^2 = x^3 - 24300$).

**Theorem (Geometry and Jacobian of Selmer's cubic).** Consider the projective plane curve $C \subset \mathbb{P}^2_{\mathbb{Q}}$ defined by

$$
F(x, y, z) = 3x^3 + 4y^3 + 5z^3 = 0.
$$

Then:

1. (**Smoothness and good reduction**) The partial derivatives $\partial_x F = 9x^2$, $\partial_y F = 12y^2$, $\partial_z F = 15z^2$ have no common nontrivial zero in $\overline{\mathbb{Q}}^3$ (nor in $\overline{\mathbb{F}}_p^3$ for any prime $p \notin \{2, 3, 5\}$). Thus $C$ is a smooth projective plane curve of degree $3$, hence of genus $g = \frac{(3-1)(3-2)}{2} = 1$, with smooth reduction $C_{\mathbb{F}_p}$ for all primes $p \ge 7$.
2. (**Jacobian and Weierstrass model**) The Jacobian $\operatorname{Jac}(C)$ is the elliptic curve $E \subset \mathbb{P}^2_{\mathbb{Q}}$ defined by $X^3 + Y^3 + 60 Z^3 = 0$ with identity $O = (1 : -1 : 0)$, isomorphic over $\mathbb{Q}$ to the short Weierstrass curve

$$
v^2 = u^3 - 432 \cdot 60^2 = u^3 - 1555200
$$

via $u = -720 Z / (X + Y)$ and $v = 2160 (X - Y) / (X + Y)$ for $X + Y \ne 0$ (with global minimal Weierstrass model $y^2 = x^3 - 24300$ obtained by scaling $u = 4x$, $v = 8y$, and complex multiplication by $\mathbb{Z}[\omega]$). Moreover, $C$ is a principal homogeneous space (torsor) of period dividing $3$ under $E$, with the degree-$9$ morphism $C \to E$ given on $xyz \ne 0$ by setting $A = 3x^3$, $B = 4y^3$, $C' = 5z^3$, $p = AB + BC' + C'A$, and $t - s = -(A - B)(B - C')(C' - A)$:

$$
u = -\frac{4p}{(xyz)^2}, \qquad v = \frac{4(t - s)}{(xyz)^3},
$$

which satisfies $v^2 = u^3 - 1555200$ identically on $C$.

## Proof sketch

Vanishing of $(9x^2, 12y^2, 15z^2)$ forces $x = y = z = 0$ whenever $\operatorname{char}(k) \notin \{2, 3, 5\}$. For $X^3 + Y^3 = -60 Z^3$, the algebraic identity $(X + Y)((X + Y)^2 + 3(X - Y)^2) = 4(X^3 + Y^3) = -240 Z^3$ transforms under $u = -720 Z/(X+Y)$ and $v = 2160(X-Y)/(X+Y)$ into $v^2 = u^3 - 432 \cdot 60^2$; dividing $1555200 = 2^6 \cdot 24300$ by $2^6$ gives $y^2 = x^3 - 24300$. On $C$, $A + B + C' = 0$ and $q = ABC' = 60(xyz)^3$, so $t = A^2 B + B^2 C' + C'^2 A$ and $s = A B^2 + B C'^2 + C' A^2$ satisfy $t + s = -3q$ and $t s = p^3 + 9q^2$, whence $(t - s)^2 = (t+s)^2 - 4ts = -4p^3 - 27q^2$; multiplying by $16/(xyz)^6$ yields $v^2 = u^3 - 432 \cdot 60^2$.

## Depends on

- [Singular points of Weierstrass cubics](../../../../AlgebraicGeometry/elliptic-curves/weierstrass-curves/singular-points-of-weierstrass-cubic.md)

## Proof depends on

- [Singular points of Weierstrass cubics](../../../../AlgebraicGeometry/elliptic-curves/weierstrass-curves/singular-points-of-weierstrass-cubic.md)

## Sources

- Ernst S. Selmer, *The Diophantine equation $ax^3 + by^3 + cz^3 = 0$*, Acta Mathematica 85 (1951), 203–362, §1 and §9, <https://doi.org/10.1007/BF02395746>.
- J. W. S. Cassels, *Lectures on Elliptic Curves*, London Mathematical Society Student Texts 24, Cambridge University Press, 1991, Chapter 18, <https://doi.org/10.1017/CBO9781139172530>.
- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §8.3, <https://doi.org/10.1090/gsm/186>.
