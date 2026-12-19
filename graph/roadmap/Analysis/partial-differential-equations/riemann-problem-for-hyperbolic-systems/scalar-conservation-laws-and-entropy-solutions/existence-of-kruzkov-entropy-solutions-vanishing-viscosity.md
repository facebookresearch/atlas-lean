# Global existence of Kružkov entropy solutions via vanishing viscosity

For every bounded measurable initial datum and $C^1$ flux, the multidimensional scalar conservation law admits a unique global Kružkov entropy solution, constructed as the zero-viscosity limit of parabolic regularizations.

Let $n \ge 1$, let $T > 0$, let $F \in C^1(\mathbb{R}; \mathbb{R}^n)$, and let $u_0 \in L^\infty(\mathbb{R}^n)$. Then there exists a unique Kružkov entropy solution $u \in L^\infty(\mathbb{R}^n \times (0, T))$ of $\partial_t u + \operatorname{div}_x F(u) = 0$ with initial data $u_0$, satisfying the maximum principle $\|u\|_{L^\infty(\mathbb{R}^n \times (0, T))} \le \|u_0\|_{L^\infty(\mathbb{R}^n)}$. The solutions $u^\varepsilon$ of the viscous equation with the same flux and data converge to $u$ as $\varepsilon \to 0^+$ (Kružkov, §4, Theorem 4):

$$
\partial_t u^\varepsilon + \operatorname{div}_x F(u^\varepsilon) = \varepsilon \Delta u^\varepsilon, \qquad u^\varepsilon(\cdot, 0) = u_0.
$$

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): order one on $\mathbb R$ for the flux.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the bounds use $p=\infty$.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): spatial derivatives in the viscous equation.
- [Kružkov entropy solution of a multidimensional scalar conservation law](kruzkov-entropy-solution.md)

## Proof depends on

- [Standard Friedrichs mollifier on Euclidean space](../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Mollification](../../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)
- [Distributional total variation and the space of BV functions](../../../function-spaces/variational-and-total-variation-regularization/multidimensional-total-variation-and-bv-space.md)
- [Spatial translation bound for Sobolev functions](sobolev-spatial-translation-bound.md): $p=1$ in dimensions $n\ge 2$.
- [An $L^1$ translation bound for functions of bounded variation on the line](bv-translation-bound-on-the-line.md): $n=1$.
- [Kolmogorov–Riesz criterion for local $L^p$ convergence](local-kolmogorov-riesz-criterion.md): $p=1$ on $\mathbb R^n\times(0,T)$.
- [A complete metric for local $L^p$ convergence](complete-metric-for-local-lp-convergence.md)
- [Compactness, completeness and total boundedness](../../../../Topology/uniform-spaces/compact-iff-complete-totally-bounded.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](kruzkov-l1-contraction-and-uniqueness.md)

## Expansion

The following steps still need separate results for the viscous Cauchy problem.

1. **Viscous solutions.** Establish global existence and the bound $\|u^\varepsilon\|_\infty\le\|u_0\|_\infty$ on the whole space. The [weak parabolic maximum principle](../../parabolic-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md) concerns bounded cylinders. The [whole-space heat equation principle](../../parabolic-equations/heat-equation/heat-equation-on-euclidean-space/whole-space-maximum-principle-under-gaussian-growth.md) has no flux term.
2. **Uniform estimates.** For smooth integrable data $u_{0,\varepsilon}$ of finite variation, establish $\|\nabla_x u^\varepsilon(\cdot,t)\|_1\le\|\nabla_x u_{0,\varepsilon}\|_1$ and obtain $L^1$ equicontinuity in time. The translation bounds above concern individual functions, not propagation of variation by the equation.
3. **Compactness.** Verify the local Fréchet–Kolmogorov hypotheses for the approximations, including translations of the zero extensions from compact space-time sets. Extract a subsequence converging in $L^1_{\mathrm{loc}}$ as viscosity tends to zero. Compare [BV compactness on bounded Lipschitz domains](../../../function-spaces/variational-and-total-variation-regularization/bv-lower-semicontinuity-and-compactness.md), which requires a bound on variation in the entire domain.
4. **Entropy and initial data.** Pass to the limit in the inequalities for smooth convex approximations of $|u-k|$ for every $k\in\mathbb R$. Verify the initial trace separately.
5. **General data and flux.** Extend the construction to bounded data and $C^1$ fluxes. Separate the fixed-flux contraction step from approximation of the flux, and establish convergence of the full viscous family with the original data.

## Sources

- H. Hanche-Olsen and H. Holden, [*The Kolmogorov–Riesz compactness theorem*](https://arxiv.org/pdf/0906.4883v2), *Expositiones Mathematicae* 28 (2010), 385–394. For the compactness and translation tools only: arXiv:0906.4883v2, §3, Theorem 5 and Corollary 8, pp. 3–6; §5, proof of Theorem 10 between (2) and (3), p. 8; §6, Lemma 11, pp. 8–9.
- [S. N. Kružkov, First order quasilinear equations in several independent variables, *Math. USSR-Sb.* 10 (1970), 217–243](https://doi.org/10.1070/SM1970v010n02ABEH002156), Section 4, Theorems 4–5, pp. 235–240.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 6.3, Theorem 6.3.1, pp. 159–164.
