# Minimum bending energy for a clamped profile with prescribed interior height and slope

Fix $L>0$ and $0<a<L$, and write $b=L-a$. Consider real $C^1$ profiles $f$ on $[0,L]$ with absolutely continuous derivative, $f''\in L^2(0,L)$, and $f(0)=f'(0)=f(L)=f'(L)=0$. Use squared norm $E(f)=\int_0^L |f''|^2\,dx$. For any $U,V\in\mathbb R$, the unique minimizer subject to $f(a)=U$, $f'(a)=V$ is

$$
 s(x)=\begin{cases}
 U H(x/a)+aV J(x/a),&0\le x\le a,\\
 U H((L-x)/b)-bV J((L-x)/b),&a\le x\le L,
 \end{cases}\qquad H(t)=3t^2-2t^3,\quad J(t)=t^3-t^2.
$$

Its energy is

$$
 12(a^{-3}+b^{-3})U^2+12(b^{-2}-a^{-2})UV+4(a^{-1}+b^{-1})V^2.
$$

In particular, the squared operator norm of height evaluation $f\mapsto f(a)$ in this space is $a^3b^3/(3L^3)$. Equality in $|f(a)|^2\le [a^3b^3/(3L^3)]E(f)$ holds exactly for the displayed profiles with $V=3(b-a)U/(2ab)$, including the zero profile.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): the profiles in the statement have absolutely continuous derivative.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Projection onto Riesz representers with Pythagorean residual](exists-mem-span-norm-sq-add.md)

## Related topics

- [The natural cubic spline minimizes curvature](../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/minimal-curvature-of-the-natural-cubic-spline.md): concerns interpolation of values under natural end conditions, rather than clamped ends and a prescribed interior derivative.

## Expansion

A good expansion links:

- a page defining the space of clamped profiles on $[0,L]$ with absolutely continuous derivative and square-integrable second derivative, with the inner product $\int_0^L f''g''\,dx$ (clamped end conditions as in Ivrii, §4.2, Example 4.2.8, (4.2.35)–(4.2.36));
- [Hermite cubic](../../approximation-theory/polynomial-approximation-and-interpolation/hermite-cubic/hermite.md), for the pieces $H$ and $J$ matching value and slope at both ends of an interval;
- [Lipschitz functions are the absolutely continuous functions with bounded derivative](../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/lipschitz-with-iff-absolutely-continuous.md), for the derivative of the two-piece profile;
- a page stating that the product of two absolutely continuous functions on an interval is absolutely continuous, with the product rule almost everywhere (integration by parts);
- a page stating that a piecewise cubic profile whose second derivative is affine on each piece is orthogonal to every profile vanishing with its derivative at the break point.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=147), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2, Example 4.2.8, (4.2.35)–(4.2.36), printed pp. 137–138: the equations are on p. 137 and the identification of both ends as clamped is on p. 138. The end data here prescribe both value and slope.

The minimizer with prescribed interior height and slope, its energy, the sharp height-evaluation constant and the equality cases are the conclusions established for these data. The main result is derived here.
