# Friedrichs symmetric hyperbolic first-order system

A first-order linear system of partial differential equations is symmetric hyperbolic in the sense of Friedrichs if every spatial coefficient matrix multiplying a first spatial derivative is symmetric.

Let $n \ge 1$, $m \ge 1$, and $T > 0$. Consider a first-order linear system for a vector-valued unknown $u : \mathbb{R}^n \times [0, T] \to \mathbb{R}^m$,

$$
\partial_t u + \sum_{j=1}^n A^j(x, t) \partial_{x_j} u + B(x, t) u = f(x, t),
$$

where $A^1, \dots, A^n, B : \mathbb{R}^n \times [0, T] \to \mathbb{R}^{m \times m}$ and $f : \mathbb{R}^n \times [0, T] \to \mathbb{R}^m$. The system is symmetric hyperbolic if each spatial flux matrix is symmetric:

$$
(A^j(x, t))^T = A^j(x, t) \qquad \text{for all } j \in \{1, \dots, n\} \text{ and } (x, t) \in \mathbb{R}^n \times [0, T].
$$

More generally, a system $A^0(x, t) \partial_t u + \sum_{j=1}^n A^j(x, t) \partial_{x_j} u + B(x, t) u = f$ is symmetric hyperbolic if $A^0$ and all $A^j$ are symmetric and $A^0(x, t) \ge \theta I_m$ uniformly for some $\theta > 0$. Examples include Maxwell's equations, linearized acoustics, linearized elastodynamics, and the wave equation written in first-order form.

## Depends on

None.

## Proof depends on

None.

## Sources

- [K. O. Friedrichs, Symmetric hyperbolic linear differential equations, *Comm. Pure Appl. Math.* 7 (1954), 345–392](https://doi.org/10.1002/cpa.3160070206), Section 1, pp. 345–349.
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.3.2, pp. 422–423.
