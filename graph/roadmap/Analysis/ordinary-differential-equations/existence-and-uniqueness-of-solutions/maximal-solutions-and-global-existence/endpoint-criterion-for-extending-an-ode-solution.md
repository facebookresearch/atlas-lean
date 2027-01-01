# Endpoint criterion for extending an ODE solution

Let $U\subseteq\mathbb R\times\mathbb R^n$ be open and $f:U\to\mathbb R^n$ continuous. Fix $(t_0,x_0)\in U$ and a solution $u$ of $u'=f(t,u)$, $u(t_0)=x_0$, on an open interval $I=(a,b)$ containing $t_0$.

For a finite right endpoint $b$, the following are equivalent:

1. For some $h>0$, the solution $u$ extends to $(a,b+h)$.
2. There are times $s_j\in I$ and a point $(b,y)\in U$ such that $(s_j,u(s_j))\to(b,y)$ as $j\to\infty$.

At a finite left endpoint $a$, the equivalence is between extension to $(a-h,b)$ for some $h>0$ and the existence of a sequence $s_j\in I$ with $(s_j,u(s_j))\to(a,y)$ for some $(a,y)\in U$.

## Depends on

- [Classical solution of a first-order initial value problem](solution-of-a-first-order-initial-value-problem.md)
- [Extensions and maximal solutions of an ordinary differential equation](extensions-and-maximal-solutions.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): convergence here means eventual membership in every open ball about the indicated point.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Mean-value bound for a continuously differentiable Banach-valued path](../../../calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-bound-for-a-continuously-differentiable-path.md)
- [Peano existence theorem on a cylinder](../picard-iteration/euler-polygons-and-the-peano-theorem/peano-existence-theorem-on-a-cylinder.md) (Teschl, 2012, Section 2.7, p. 56, Theorem 2.19)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [The punctured slope criterion](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-as-limits-of-divided-differences/the-punctured-slope-criterion.md)
- [Derivative of a continuous affine map](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md)
- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)

## Expansion

- The full limit $\lim_{t\uparrow b}u(t)=y$ whenever $(s_j,u(s_j))\to(b,y)\in U$ for some sequence $s_j\in(a,b)$ (Teschl, 2012, Section 2.6, p. 52, Lemma 2.14, (2.65)).
- Differentiability at the join: a continuous $v\colon(a,b+h)\to\mathbb R^n$ differentiable on $(a,b)$ and $(b,b+h)$ with $\lim_{t\uparrow b}v'(t)=\lim_{t\downarrow b}v'(t)=f(b,y)$ has derivative $f(b,y)$ at $b$ (used without proof in Teschl, 2012, Section 2.6, p. 52, proof of Lemma 2.14).
- Time reversal of extensions: $u$ extends past a finite left endpoint $a$ if $w(t)=u(-t)$ on $(-b,-a)$ extends past its right endpoint $-a$ as a solution of $w'=-f(-t,w)$ (used without proof in Teschl, 2012, Section 2.6, p. 52, Lemma 2.14).

## Related topics

- [Gluing solutions of an ODE](has-deriv-at-piecewise-union-of-eq-on.md): gluing on overlapping open sets when the solutions agree there.
- [Cauchy–Peano existence theorem](../cauchy-peano-exists.md): local existence for a field continuous on the whole space.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012. In the author's preliminary version: §2.6, Lemma 2.14, (2.64), and its proof, p. 52; §2.2, (2.10), p. 36, for the initial value problem.
