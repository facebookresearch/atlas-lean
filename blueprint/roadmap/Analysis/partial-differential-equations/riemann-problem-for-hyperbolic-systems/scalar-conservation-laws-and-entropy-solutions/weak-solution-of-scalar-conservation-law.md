# Integral weak solution of a scalar conservation law

Because nonlinear characteristics can cross in finite time and form shocks, solutions of scalar conservation laws are formulated distributionally by integrating against compactly supported smooth test functions.

Let $n \ge 1$, let $T > 0$, let $F : \mathbb{R} \to \mathbb{R}^n$ be a locally Lipschitz (or $C^1$) flux function, and let $u_0 \in L^\infty(\mathbb{R}^n)$. A function $u \in L^\infty(\mathbb{R}^n \times (0, T))$ is an integral weak solution of the Cauchy problem

$$
\partial_t u + \operatorname{div}_x F(u) = 0 \quad \text{in } \mathbb{R}^n \times (0, T), \qquad u(\cdot, 0) = u_0 \quad \text{on } \mathbb{R}^n
$$

if for every test function $\varphi \in C_c^\infty(\mathbb{R}^n \times [0, T))$,

$$
\int_0^T \int_{\mathbb{R}^n} \bigl( u(x, t) \partial_t \varphi(x, t) + F(u(x, t)) \cdot \nabla_x \varphi(x, t) \bigr)\,dx\,dt + \int_{\mathbb{R}^n} u_0(x) \varphi(x, 0)\,dx = 0.
$$

Every classical $C^1$ solution is an integral weak solution by integration by parts, while discontinuous shock profiles are admitted as well.

## Expansion

Statement prerequisites:

- [Test function on an open set](../../weak-solutions-of-elliptic-equations/is-test-function-on.md)

Proof prerequisites:

- [Test function on an open set](../../weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 3.4.1, pp. 137–139.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 4.1, pp. 77–80.
