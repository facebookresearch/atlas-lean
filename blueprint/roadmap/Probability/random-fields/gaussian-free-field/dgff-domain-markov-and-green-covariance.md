# Green-function covariance and domain Markov property of the discrete GFF

The covariance of the zero-boundary discrete GFF equals the discrete Green's function $G_{V_0}(x, y) = (-\Delta_G|_{V_0})^{-1}(x, y)$, and conditional on its values outside a subset $U \subset V_0$, the field splits into a discrete harmonic extension plus an independent DGFF on $U$.

Let $h$ be the zero-boundary discrete Gaussian free field on a finite connected weighted graph $G = (V, E)$ with nonempty boundary $\partial V$ and interior $V_0 = V \setminus \partial V$. Let $G_{V_0}(x, y) = (-\Delta_G|_{V_0})^{-1}(x, y)$ be the discrete Dirichlet Green's function (equivalently, the expected weighted time spent at $y$ by the continuous-time random walk started at $x$ before hitting $\partial V$). Then:

1. **Green-function covariance:** for all $x, y \in V_0$,

    $$
    \operatorname{Cov}\bigl(h(x), h(y)\bigr) = G_{V_0}(x, y).
    $$

2. **Domain Markov property:** for any nonempty subset $U \subset V_0$, write $h = h_U + \mathfrak{h}_U$, where $\mathfrak{h}_U$ is the unique function agreeing with $h$ on $V \setminus U$ and discrete harmonic on $U$ ($\Delta_G \mathfrak{h}_U = 0$ on $U$). Then $h_U$ is independent of $\sigma(h(x) : x \in V \setminus U)$ and has the law of a zero-boundary DGFF on $U$ (with boundary $V \setminus U$).

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](discrete-gaussian-free-field.md)

## Proof depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](discrete-gaussian-free-field.md)

## Sources

- S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related Fields 139 (2007), 521–541, [Springer](https://doi.org/10.1007/s00440-006-0050-1), Section 2.2 and Section 2.6.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 1 (Green's function and domain Markov property).
