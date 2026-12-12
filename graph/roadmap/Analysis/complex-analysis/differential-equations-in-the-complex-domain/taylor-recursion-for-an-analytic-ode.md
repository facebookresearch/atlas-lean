# Taylor coefficient recursion for a scalar analytic differential equation

Let $w$ solve $w'=f(z,w)$ with $w(a)=b$, where $f$ is scalar-valued and analytic on a domain containing $(a,b)$. Starting with $F_1(z,v_0)=f(z,v_0)$, define $F_{j+1}$ for $j\ge1$ by

$$
F_{j+1}(z,v_0,\ldots,v_j)=\partial_z F_j(z,v_0,\ldots,v_{j-1})+
\sum_{k=0}^{j-1}v_{k+1}\,\partial_{v_k}F_j(z,v_0,\ldots,v_{j-1}).
$$

Put $d_0=b$ and $d_j=F_j(a,d_0,\ldots,d_{j-1})$ for $j\ge1$. Then $d_j=w^{(j)}(a)$, so the coefficient of $(z-a)^j$ in $w$ is $d_j/j!$.

In the pinned Mathlib, `Complex.taylorSeries_eq_on_ball` writes a function holomorphic on a disc as its Taylor series there.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [The divided differences at the base point are the Taylor coefficients](../cauchy-theory/isolated-singularities/iterate-dslope-self.md)
- [Jet functions of a scalar analytic differential equation](jet-functions-of-a-scalar-analytic-equation.md)

## Proof depends on

- [Existence disc for a scalar analytic initial-value problem](existence-disc-for-an-analytic-initial-value-problem.md)
- [Derivatives of a solution along its jet](derivatives-of-a-solution-along-its-jet.md)
- [Hartogs' theorem on separate analyticity on an open set](../several-complex-variables/hartogs-theorem-on-separate-analyticity/separate-analyticity-on-an-open-set.md): a function analytic in each variable is complex differentiable in all of them.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, Theorem 4.3, (4.18)–(4.19), p. 115, and the expansion (4.4), p. 112. The existence-disc theorem supplies the analytic solution; for a solution already given, the recursion follows by differentiation and the chain rule, not from the radius estimate.
