# Affine substitution and maximal branches of a quadratic equation

For the scalar differential equation

$$
y'(x)=(x-y(x)+1)^2,
$$

every real solution on a nonempty open interval is a restriction of the line $y(x)=x$ or of a branch of

$$
y_D(x)=x+\frac{2}{1-D e^{2x}},\qquad D\in\mathbb R.
$$

The two affine solutions are different: $D=0$ gives $y=x+2$, while no finite $D$ gives $y=x$. The latter line and all the branches with $D\le0$ have maximal interval $\mathbb R$. If $D>0$, put $x_*=-\tfrac12\log D$. The same expression then gives two solutions with different maximal intervals, $(-\infty,x_*)$ and $(x_*,\infty)$, not one solution on an interval crossing $x_*$.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the equation is imposed at every point of the open interval.
- [Real logarithm](../../special-functions/elementary-transcendental-functions/real-logarithm/log.md): the real logarithm is the inverse of the real exponential on positive values.

## Proof sketch

Set $v=x-y+1$. Then $v'=1-v^2$, so the equilibria $v=1$ and $v=-1$ give the two affine solutions. For $v\ne\pm1$, separation gives

$$
\tfrac12\log\left|\frac{v+1}{v-1}\right|=x+C.
$$

The quotient has constant sign on such a branch. Restoring that sign after exponentiation gives $(v+1)/(v-1)=D e^{2x}$, which yields $y_D$.

To check that no branch was lost at an equilibrium, on any connected component where $v\ne1$ differentiate $e^{-2x}(v+1)/(v-1)$. Its derivative is zero since $v'=1-v^2$, including at $v=-1$. It equals a single finite constant $D$ there. At an endpoint interior to the original solution interval where $v$ reached $1$, the quotient would be unbounded, contradicting $(v+1)/(v-1)=D e^{2x}$. Thus either $v=1$ throughout or the formula with one $D$ holds throughout. Conversely, differentiating $y_D$ gives $(x-y_D+1)^2$ wherever its denominator is nonzero. For positive $D$ the denominator vanishes only at $x_*$ and the fraction is unbounded from either side. Continuity rules out a real solution through this pole.

## Proof depends on

- [The exponential path solves the linear growth equation](exponential-growth-path/exp-growth-path-has-deriv-at.md): differentiate the exponential factor in the first integral.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): a differentiable first integral with zero derivative is constant on each interval.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), §1.5.1, worked substitution, printed p. 46](https://www.jirka.org/diffyqs/diffyqs.pdf#page=46). The substitution, both affine solutions, and the exponential family are given there. The no-switching check and maximal intervals are deduced here from the formula.
