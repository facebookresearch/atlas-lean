# Strong solutions of a reaction-diffusion system with homogeneous Neumann conditions

Let $\Omega \subset \mathbb{R}^n$, $n \ge 1$, be a bounded domain with smooth boundary $\partial\Omega$ and unit outward normal
$\nu$. Let $m \ge 1$, let $d_1, \dots, d_m > 0$ be diffusion coefficients, let $f = (f_1, \dots, f_m) : \mathbb{R}^m \to \mathbb{R}^m$,
and let $u_{1,0}, \dots, u_{m,0}$ be initial data on $\Omega$. Consider the system

$$
\begin{aligned}
\partial_t u_i - d_i\,\Delta u_i &= f_i(u) && \text{in } \Omega \times (0, T),\\
\nabla u_i \cdot \nu &= 0 && \text{on } \partial\Omega \times (0, T),\\
u_i(x, 0) &= u_{i,0}(x) && \text{for } x \in \Omega,
\end{aligned}
$$

for $i = 1, \dots, m$, where $u = (u_1, \dots, u_m)$ and $\Delta$ is the Laplacian in $x$. For $0 < T \le \infty$, a *strong
solution* (also called a classical solution) of the system on $(0, T)$ is a vector $u = (u_1, \dots, u_m)$ of functions on
$\Omega \times [0, T)$ such that, for every $i$:

- $u_i$ is continuous from $[0, T)$ into the space [$L^p(\Omega)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for Lebesgue measure on $\Omega$, for every $p > n$;
- $u_i$ is essentially bounded on $\Omega \times (0, \tau)$ for every $0 < \tau < T$;
- $u_i$ is twice continuously differentiable on $(0, T) \times \Omega$;

and $u$ satisfies the three relations of the system pointwise. The value $T = \infty$ is allowed, and then $[0, T)$ is
$[0, \infty)$. The definition does not say separately how $\nabla u_i$ is defined on $\partial\Omega$; the pointwise Neumann
relation presupposes that it extends there.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Domain with `Cᵏ` boundary](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md), for every $k$ (smooth boundary).
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

None.

## Sources

- J. Morgan and B. Q. Tang, [*Boundedness for reaction-diffusion systems with Lyapunov functions and intermediate sum conditions*](https://doi.org/10.1088/1361-6544/ab8772), Nonlinearity 33 (2020) 3105-3133, system (1), p. 3106, and Definition 2.1, p. 3111.
