# Infinite-order point on y^2 = x^3 - 25x via duplication and Nagell–Lutz

On the congruent-number elliptic curve $E_5 \colon y^2 = x^3 - 25x$, the rational point $P = (-4, 6)$ doubles to $2P = (1681/144, -62279/1728)$ with non-integral $x$-coordinate, proving by Nagell–Lutz that $P$ has infinite order and $\operatorname{rk} E_5(\mathbb{Q}) \ge 1$.

Let $E_5 \colon y^2 = x^3 - 25x$ over $\mathbb{Q}$ (discriminant $\Delta(E_5) = 10^6 = 2^6 \cdot 5^6 \ne 0$). Then:

1. $P = (-4, 6)$ lies in $E_5(\mathbb{Q})$;
2. its double under the Weierstrass group law is

$$
2P = \left(\frac{1681}{144}, -\frac{62279}{1728}\right);
$$

3. because $x(2P) = \frac{1681}{144} \notin \mathbb{Z}$, the point $2P$ (and therefore $P$) has infinite order in $E_5(\mathbb{Q})$;
4. consequently, $\operatorname{rk} E_5(\mathbb{Q}) \ge 1$ and $5$ is a congruent number, realized by the rational right triangle with legs $\frac{3}{2}, \frac{20}{3}$ and hypotenuse $\frac{41}{6}$.

Analytically, the global root number of $E_5$ is $w(E_5) = -1$ (so $L(E_5, 1) = 0$ by the functional equation); given $L'(E_5, 1) \ne 0$, the Gross–Zagier–Kolyvagin rank-one theorem gives $\operatorname{rk} E_5(\mathbb{Q}) = 1$.

## Proof sketch

Direct substitution checks $6^2 = 36 = (-4)^3 - 25(-4) = -64 + 100$, so $P = (-4, 6) \in E_5(\mathbb{Q})$. Since $y(P) = 6 \ne 0$, the tangent slope to $y^2 = x^3 - 25x$ at $P$ is

$$
\lambda = \frac{3x(P)^2 - 25}{2y(P)} = \frac{3(-4)^2 - 25}{12} = \frac{23}{12}.
$$

The duplication formula then gives

$$
x(2P) = \lambda^2 - 2x(P) = \frac{529}{144} + 8 = \frac{1681}{144}, \qquad y(2P) = \lambda\bigl(x(P) - x(2P)\bigr) - y(P) = \frac{23}{12}\left(-\frac{2257}{144}\right) - 6 = -\frac{62279}{1728}.
$$

Since $\gcd(1681, 144) = \gcd(41^2, 12^2) = 1$, $x(2P)$ is not an integer. By Nagell–Lutz integrality applied to the integral short Weierstrass equation $y^2 = x^3 - 25x$, $2P$ cannot be a torsion point; hence $P$ has infinite order, so $\operatorname{rk} E_5(\mathbb{Q}) \ge 1$. Under the congruent-number correspondence, $P = (-4, 6)$ yields $a = |x^2 - 25|/|y| = \frac{9}{6} = \frac{3}{2}$, $b = |10x|/|y| = \frac{40}{6} = \frac{20}{3}$, and $c = (x^2 + 25)/|y| = \frac{41}{6}$, satisfying $a^2 + b^2 = c^2$ and $\frac{1}{2} ab = 5$.

## Depends on

- [Torsion subgroup of the congruent-number elliptic curve](congruent-number-curve-torsion.md), contrasting the torsion subgroup of $E_5$ with the infinite-order point $P$
- [A positive integer n is congruent iff the curve y^2 = x^3 − n^2 x has a rational point with y ≠ 0](../../../../AlgebraicGeometry/elliptic-curves/congruent-number-elliptic-curve.md), for the congruent-number elliptic curve $E_5$ and its right-triangle correspondence
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E_5(\mathbb{Q}) \ge 1$
- [Nagell–Lutz theorem](../mordell-weil-and-descent/nagell-lutz-discriminant-divisibility.md), for the integrality criterion ruling out finite order
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the root number $w(E_5) = -1$ and vanishing of $L(E_5, 1)$
- [Gross–Zagier–Kolyvagin, rank-one implication](../../rank-eq-one-of-simple-zero-l-series.md), for the analytic-rank-one conclusion when $L'(E_5, 1) \ne 0$

## Proof depends on

- [Nagell–Lutz theorem](../mordell-weil-and-descent/nagell-lutz-discriminant-divisibility.md), for the Nagell–Lutz criterion excluding non-integral torsion points
- [Nagell–Lutz integrality](../../../diophantine-equations/higher-degree-equations/generalized-fruit-equation/short-weierstrass-torsion-integral.md), for the integrality clause applied to $2P$
- [A positive integer n is congruent iff the curve y^2 = x^3 − n^2 x has a rational point with y ≠ 0](../../../../AlgebraicGeometry/elliptic-curves/congruent-number-elliptic-curve.md), converting $P = (-4, 6)$ to the right triangle $(3/2, 20/3, 41/6)$
- [Gross–Zagier–Kolyvagin, rank-one implication](../../rank-eq-one-of-simple-zero-l-series.md), linking $L(E_5, 1) = 0, L'(E_5, 1) \ne 0$ to $\operatorname{rk} E_5(\mathbb{Q}) = 1$

## Sources

- Neal Koblitz, [*Introduction to Elliptic Curves and Modular Forms*](https://doi.org/10.1007/978-1-4612-0909-6), 2nd ed., GTM 97, Springer, 1993, Chapter I, §§1, 9, pp. 1–7, 42–46.
- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter III, §2, and Chapter VIII, Theorem VIII.7.1 and Corollary VIII.7.2, pp. 53–59, 239–241.
- Jerrold B. Tunnell, [*A classical Diophantine problem and modular forms of weight $3/2$*](https://doi.org/10.1007/BF01389327), Invent. Math. 72 (1983), 323–334.
