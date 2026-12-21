# Mass dissipation makes the weighted total mass nonincreasing

Let $\Omega \subset \mathbb{R}^n$, $n \ge 1$, be a bounded domain with smooth boundary, let $m \ge 1$, $d_1, \dots, d_m > 0$ and
$f = (f_1, \dots, f_m) : \mathbb{R}^m \to \mathbb{R}^m$, and let $u = (u_1, \dots, u_m)$ be a
[strong solution](strong-solutions-of-neumann-reaction-diffusion-systems.md) on $(0, T)$, $0 < T \le \infty$, of

$$
\partial_t u_i - d_i\,\Delta u_i = f_i(u) \ \text{ in } \Omega \times (0, T), \qquad \nabla u_i \cdot \nu = 0 \ \text{ on } \partial\Omega \times (0, T),
$$

$i = 1, \dots, m$, with $u_i \ge 0$ for every $i$. Suppose there are weights $\alpha_1, \dots, \alpha_m > 0$ such that

$$
\sum_{i=1}^m \alpha_i f_i(v) \le 0 \qquad \text{for all } v \in [0, \infty)^m.
$$

Then the weighted total mass

$$
M(t) = \sum_{i=1}^m \alpha_i \int_\Omega u_i(x, t)\,dx
$$

is differentiable on $(0, T)$ with $M'(t) \le 0$ for every $0 < t < T$, so $M$ is nonincreasing on $(0, T)$. With all
$\alpha_i = 1$: if $\sum_i f_i \le 0$ on $[0, \infty)^m$, then the total mass $\sum_i \int_\Omega u_i(x, t)\,dx$ has a
nonpositive derivative and is nonincreasing on $(0, T)$.

## Remarks

The source's claims beyond the statement above. Morgan and Tang (p. 3107) add that, since the solution is nonnegative,
this bound on the weighted mass keeps the solution bounded in $L^\infty(0, T; L^1(\Omega))$ with a bound that does not
depend on $T$ below the maximal existence time, and that this bound alone does not give global existence.

## Depends on

- [Strong solutions of a reaction-diffusion system with homogeneous Neumann conditions](strong-solutions-of-neumann-reaction-diffusion-systems.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for the integrals over $\Omega$.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md) for $M'(t) = \sum_i \alpha_i \int_\Omega \partial_t u_i(x, t)\,dx$.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md), item 1 (the Gauss divergence theorem, for $n \ge 2$), which with the Neumann condition gives $\int_\Omega \Delta u_i(x, t)\,dx = 0$.
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) for the same step when $n = 1$.

## Sources

- J. Morgan and B. Q. Tang, [*Boundedness for reaction-diffusion systems with Lyapunov functions and intermediate sum conditions*](https://doi.org/10.1088/1361-6544/ab8772), Nonlinearity 33 (2020) 3105-3133, §1, p. 3107: mass dissipation condition (3), and the nonpositive time derivative of the weighted mass that (3) gives with the homogeneous Neumann condition. The source states the derivative bound; that $M$ is nonincreasing on $(0, T)$ is this page's own reading of it.
