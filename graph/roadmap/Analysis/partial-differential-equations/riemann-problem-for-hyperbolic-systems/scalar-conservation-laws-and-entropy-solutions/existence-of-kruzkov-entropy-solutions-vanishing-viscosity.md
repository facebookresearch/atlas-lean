# Global existence of Kružkov entropy solutions via vanishing viscosity

For every bounded measurable initial datum and $C^1$ flux, the multidimensional scalar conservation law admits a unique global Kružkov entropy solution, constructed as the zero-viscosity limit of parabolic regularizations.

Let $n \ge 1$, let $T > 0$, let $F \in C^1(\mathbb{R}; \mathbb{R}^n)$, and let $u_0 \in L^\infty(\mathbb{R}^n)$. Then there exists a unique Kružkov entropy solution $u \in L^\infty(\mathbb{R}^n \times (0, T))$ of $\partial_t u + \operatorname{div}_x F(u) = 0$ with initial data $u_0$, satisfying the maximum principle $\|u\|_{L^\infty(\mathbb{R}^n \times (0, T))} \le \|u_0\|_{L^\infty(\mathbb{R}^n)}$. The solutions $u^\varepsilon$ of the viscous equation with the same flux and data converge to $u$ as $\varepsilon \to 0^+$ (Kružkov, §4, Theorem 4):

$$
\partial_t u^\varepsilon + \operatorname{div}_x F(u^\varepsilon) = \varepsilon \Delta u^\varepsilon, \qquad u^\varepsilon(\cdot, 0) = u_0.
$$

## Depends on

- [Kružkov entropy solution of a multidimensional scalar conservation law](kruzkov-entropy-solution.md)

## Proof depends on

- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](kruzkov-l1-contraction-and-uniqueness.md)

## Expansion

A complete decomposition requires separate pages for: (1) global existence and whole-space parabolic maximum principle $\|u^\varepsilon\|_{L^\infty} \le \|u_0\|_{L^\infty}$ for the viscous Cauchy problem $u^\varepsilon_t + \operatorname{div} F(u^\varepsilon) = \varepsilon \Delta u^\varepsilon$ on $\mathbb{R}^n \times (0, T)$; (2) uniform $L^1$ spatial-translation (BV) bounds $\|\nabla_x u^\varepsilon(\cdot, t)\|_{L^1} \le \|\nabla_x u_{0,\varepsilon}\|_{L^1}$ for smoothed data $u_{0,\varepsilon}$ and $L^1$ temporal equicontinuity; (3) Fréchet–Kolmogorov compactness in $L^1_{\mathrm{loc}}$ as $\varepsilon \to 0^+$; (4) passing to the limit in smoothed convex entropies $\eta_\delta(u - k)$ to verify all Kružkov inequalities; and (5) extending to general $C^1$ flux $F$ and $u_0 \in L^\infty(\mathbb{R}^n)$ via Kružkov's $L^1$ contraction.

## Sources

- [S. N. Kružkov, First order quasilinear equations in several independent variables, *Math. USSR-Sb.* 10 (1970), 217–243](https://doi.org/10.1070/SM1970v010n02ABEH002156), Section 4, Theorems 4–5, pp. 235–240.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 6.3, Theorem 6.3.1, pp. 159–164.
