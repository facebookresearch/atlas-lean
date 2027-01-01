# Vertical exponent on the degenerate Hénon slice

For $0<a\le 2$ put $Q_a(x)=1-ax^2$ on $\mathbb R$ and
$H_{a,0}(x,y)=(Q_a(x)+y,0)$ on $\mathbb R^2$. Let $z=(u,au^2)$ for any $u\in\mathbb R$,
so the allowed starting points are precisely those mapped to $(1,0)$, including the origin.
Write superscripts for iterates, $D$ for the derivative and $e_2=(0,1)$ for the vertical
unit vector. Use the Euclidean norm and the natural logarithm with $\log 0=-\infty$.

The two upper exponents agree in the extended reals:

$$
\limsup_{n\to\infty}\frac{1}{n}\log\|D H_{a,0}^n(z)e_2\|
=
\limsup_{n\to\infty}\frac{1}{n}\log |D Q_a^n(1)|.
$$

In particular, with the explicit convention $z_0=(0,0)$ at $b=0$, the Hénon exponent
is positive if and only if the quadratic exponent at the critical value $1$ is positive.

## Depends on

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md), only on positive arguments.
- The extended-real limit superior, defined as the infimum of the suprema of the tails.

## Proof depends on

- [Chain rule in one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- Multiplication of a sequence by positive factors tending to one preserves its extended-real limit superior.

## Expansion

Check the shift of the iteration index and the case of a zero derivative in the commit message.
The choice of the origin on this slice is explicit, not an assertion about the convention off the slice.

## Sources

The comparison is derived here. For the two exponent conventions see A. Arbieto and C. Matheus,
*Decidability of chaos for some families of dynamical systems*, Foundations of Computational
Mathematics 4 (2004), §2(a) of arXiv:math/0212101v2.
