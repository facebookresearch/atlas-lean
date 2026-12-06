# Kružkov entropy solution of a multidimensional scalar conservation law

A Kružkov entropy solution is a bounded measurable function satisfying a one-parameter family of distributional entropy inequalities against all constant states $k \in \mathbb{R}$ and attaining its initial data in $L^1_{\mathrm{loc}}$.

Let $n \ge 1$, let $T > 0$, let $F : \mathbb{R} \to \mathbb{R}^n$ be $C^1$ (or locally Lipschitz), and let $u_0 \in L^\infty(\mathbb{R}^n)$. A function $u \in L^\infty(\mathbb{R}^n \times (0, T))$ is a Kružkov entropy solution of $\partial_t u + \operatorname{div}_x F(u) = 0$ with initial data $u_0$ if:

1. (**Kružkov entropy inequalities**) for every constant $k \in \mathbb{R}$ and every nonnegative test function $\varphi \in C_c^\infty(\mathbb{R}^n \times (0, T))$,

$$
\int_0^T \int_{\mathbb{R}^n} \Bigl( |u(x, t) - k| \, \partial_t \varphi(x, t) + \operatorname{sgn}\bigl(u(x, t) - k\bigr) \bigl(F(u(x, t)) - F(k)\bigr) \cdot \nabla_x \varphi(x, t) \Bigr)\,dx\,dt \ge 0;
$$

2. (**Initial condition**) there exists a set $\mathcal{E} \subset (0, T)$ of Lebesgue measure zero such that for every $R > 0$,

$$
\lim_{\substack{t \to 0^+ \\ t \notin \mathcal{E}}} \int_{|x| \le R} |u(x, t) - u_0(x)|\,dx = 0.
$$

Taking $k = \pm \|u\|_{L^\infty}$ in (1) recovers both signs of the interior distributional conservation law on $\mathbb{R}^n \times (0, T)$, and combining this with the $L^1_{\mathrm{loc}}$ initial-trace condition (2) yields the full integral weak formulation.

## Depends on

- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md)
- [Test function on an open set](../../weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md)

## Sources

- [S. N. Kružkov, First order quasilinear equations in several independent variables, *Math. USSR-Sb.* 10 (1970), 217–243](https://doi.org/10.1070/SM1970v010n02ABEH002156), Section 2, Definition 1, pp. 222–223.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 6.2, pp. 151–153.
