# Global existence in Sobolev spaces for linear symmetric hyperbolic systems

For smooth bounded coefficients, the Cauchy problem for a linear Friedrichs symmetric hyperbolic system on $\mathbb{R}^n \times [0, T]$ has a unique global solution in $C([0, T]; H^s(\mathbb{R}^n))$ for every integer Sobolev order $s \ge 0$.

Let $\partial_t u + \sum_{j=1}^n A^j(x, t) \partial_{x_j} u + B(x, t) u = f$ be a symmetric hyperbolic system on $\mathbb{R}^n \times [0, T]$ whose coefficient matrices $A^j, B$ are smooth with all spatial and temporal derivatives bounded on $\mathbb{R}^n \times [0, T]$. For every integer $s \ge 0$, every $g \in H^s(\mathbb{R}^n; \mathbb{R}^m)$, and every $f \in L^2(0, T; H^s(\mathbb{R}^n; \mathbb{R}^m))$, there exists a unique solution $u \in C([0, T]; H^s(\mathbb{R}^n; \mathbb{R}^m))$ with $u(\cdot, 0) = g$, satisfying

$$
\max_{0 \le t \le T} \|u(t)\|_{H^s(\mathbb{R}^n)} \le C(s, T, A^j, B) \bigl( \|g\|_{H^s(\mathbb{R}^n)} + \|f\|_{L^2(0, T; H^s(\mathbb{R}^n))} \bigr).
$$

If furthermore $s > n / 2 + 1$ and $f \in C([0, T]; H^{s-1}(\mathbb{R}^n; \mathbb{R}^m))$, then $\partial_t u \in C([0, T]; H^{s-1}(\mathbb{R}^n; \mathbb{R}^m))$ and the Sobolev embedding yields a unique classical $C^1(\mathbb{R}^n \times [0, T])$ solution.

## Depends on

- [Friedrichs symmetric hyperbolic first-order system](symmetric-hyperbolic-first-order-system.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [L² energy estimate and uniqueness for symmetric hyperbolic systems](energy-estimate-for-symmetric-hyperbolic-systems.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A complete decomposition requires separate pages for: (1) the Friedrichs commutator lemma bounding $\|[\eta_\varepsilon *, A^j \partial_{x_j}] u\|_{L^2} \le C \|u\|_{L^2}$ uniformly in $\varepsilon > 0$; (2) the regularized Banach-space ODE $u_t^\varepsilon + \eta_\varepsilon * (\sum_j A^j \partial_{x_j}(\eta_\varepsilon * u^\varepsilon)) + B u^\varepsilon = f$ solved by Picard–Lindelöf; (3) uniform $H^s$ energy estimates for $u^\varepsilon$ via spatial differentiation and the commutator bound; and (4) passage to the limit as $\varepsilon \to 0^+$ and strong time continuity in $C([0, T]; H^s(\mathbb{R}^n))$.

## Sources

- [K. O. Friedrichs, Symmetric hyperbolic linear differential equations, *Comm. Pure Appl. Math.* 7 (1954), 345–392](https://doi.org/10.1002/cpa.3160070206), Sections 4–6, pp. 358–375.
- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.3.2 ($L^2$/$H^1$ existence via vanishing viscosity), pp. 424–429.
