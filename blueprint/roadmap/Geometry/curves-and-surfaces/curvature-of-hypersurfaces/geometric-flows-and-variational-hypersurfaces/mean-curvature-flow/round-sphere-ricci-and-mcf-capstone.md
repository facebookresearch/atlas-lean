# Worked capstone: exact Ricci flow and mean curvature flow on the round n-sphere

On the round $n$-sphere $S^n(R_0)$ ($n \ge 2$, $R_0 > 0$), Ricci flow shrinks $R(t)^2 = R_0^2 - 2(n - 1)t$ to extinction at $T_{\mathrm{RF}} = \frac{R_0^2}{2(n - 1)}$ with $R_{\mathrm{scal}}(t) = \frac{n}{2(T_{\mathrm{RF}} - t)}$, while MCF gives $R(t)^2 = R_0^2 - 2nt$, $T_{\mathrm{MCF}} = \frac{R_0^2}{2n}$, and $|A|^2(T_{\mathrm{MCF}} - t) = \frac{1}{2}$.

Let $n \ge 2$, $R_0 > 0$, and let $S^n(R_0) = \{x \in \mathbb{R}^{n+1} : \|x\| = R_0\}$ carry the induced round metric $g_0 = R_0^2 g_{S^n(1)}$, where $g_{S^n(1)}$ is the unit round $n$-sphere metric satisfying $\operatorname{Ric}(g_{S^n(1)}) = (n - 1) g_{S^n(1)}$ and scalar curvature $R_{\mathrm{scal}}(g_{S^n(1)}) = n(n - 1)$.

1. (**Exact solution of Hamilton's Ricci flow.**) Under the homothetic ansatz $g(t) = R(t)^2 g_{S^n(1)}$, scaling invariance of the Ricci tensor gives $\operatorname{Ric}(g(t)) = (n - 1) g_{S^n(1)} = \frac{n - 1}{R(t)^2} g(t)$. The Ricci flow equation $\partial_t g = -2\operatorname{Ric}(g)$ therefore reduces to the scalar ODE $\frac{d}{dt}(R(t)^2) = -2(n - 1)$ with $R(0)^2 = R_0^2$. By uniqueness of short-time Ricci flow, the unique maximal smooth solution exists on $[0, T_{\mathrm{RF}})$ with

$$R(t)^2 = R_0^2 - 2(n - 1)t, \qquad T_{\mathrm{RF}} = \frac{R_0^2}{2(n - 1)},$$

and its scalar curvature blows up at the sharp Type-I rate

$$R_{\mathrm{scal}}(t) = \frac{n(n - 1)}{R(t)^2} = \frac{n(n - 1)}{2(n - 1)(T_{\mathrm{RF}} - t)} = \frac{n}{2(T_{\mathrm{RF}} - t)} \qquad \text{for all } t \in [0, T_{\mathrm{RF}}),$$

attaining exact equality in the scalar-curvature minimum principle horizon bound $T_{\mathrm{RF}} = \frac{n}{2 R_{\min}(0)}$ and solving $\frac{d}{dt} R_{\mathrm{scal}} = 2|\operatorname{Ric}|_{g(t)}^2 = \frac{n}{2(T_{\mathrm{RF}} - t)^2}$.

2. (**Exact solution of mean curvature flow in $\mathbb{R}^{n+1}$.**) For the concentric sphere immersion $X(p, t) = R(t)\omega(p)$ ($\omega \in S^n(1)$) with outward unit normal $\nu = \omega$, every principal curvature equals $\kappa_i(t) = 1/R(t)$, so the scalar mean curvature is $H(t) = n/R(t)$ and $|A|^2(t) = n/R(t)^2$. The MCF equation $\partial_t X = -H\nu = -(n/R(t))\nu$ reduces to $R'(t) = -n/R(t)$, equivalently $\frac{d}{dt}(R(t)^2) = -2n$ with $R(0)^2 = R_0^2$. By uniqueness, the maximal smooth MCF exists on $[0, T_{\mathrm{MCF}})$ with

$$R(t)^2 = R_0^2 - 2nt, \qquad T_{\mathrm{MCF}} = \frac{R_0^2}{2n} = \frac{n - 1}{n}\,T_{\mathrm{RF}} < T_{\mathrm{RF}},$$

and the squared norm of the second fundamental form satisfies Huisken's Type-I identity identically:

$$|A|^2(t) = \frac{n}{R(t)^2} = \frac{n}{2n(T_{\mathrm{MCF}} - t)} = \frac{1}{2(T_{\mathrm{MCF}} - t)}, \qquad |A|^2(t)\,(T_{\mathrm{MCF}} - t) = \frac{1}{2}$$

for all $t \in [0, T_{\mathrm{MCF}})$, exhibiting $M_t = \sqrt{T_{\mathrm{MCF}} - t}\,S^n(\sqrt{2n})$ as an exact self-shrinker attaining equality in both Huisken's monotonicity formula and the mean-curvature horizon bound $T_{\mathrm{MCF}} = \frac{n}{2 H_{\min}(0)^2}$.

## Depends on

- [Round Sphere Metric](../../../../riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Hamilton's Ricci flow equation](../../../../riemannian-geometry/ricci-solitons/ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Scalar curvature and volume evolution along Ricci flow](../../../../riemannian-geometry/ricci-solitons/ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)
- [Mean curvature of the unit sphere](../../level-set-mean-curvature-sphere.md)
- [Mean curvature flow of hypersurfaces](mean-curvature-flow-equation.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Type I and Type II singularities and self-shrinkers of MCF](mcf-singularity-types-and-self-shrinkers.md)

## Proof depends on

- [Round Sphere Metric](../../../../riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](../../../../riemannian-geometry/ricci-solitons/ricci-flow-and-perelman-monotonicity/hamilton-deturck-short-time-existence.md)
- [Scalar curvature and volume evolution along Ricci flow](../../../../riemannian-geometry/ricci-solitons/ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)
- [Mean curvature of the unit sphere](../../level-set-mean-curvature-sphere.md)
- [Mean curvature flow of hypersurfaces](mean-curvature-flow-equation.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Huisken's backward-heat-kernel monotonicity formula for MCF](huisken-monotonicity-formula.md)

## Sources

- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS Mathematical Surveys and Monographs 110, 2004, Ch. 1, §1.3, pp. 17–19.
- G. Huisken, [*Flow by mean curvature of convex surfaces into spheres*](https://doi.org/10.4310/jdg/1214438998), J. Differential Geom. 20 (1984), 237–266, §1.
- C. Mantegazza, [*Lecture Notes on Mean Curvature Flow*](https://doi.org/10.1007/978-3-0348-0145-4), Birkhäuser, 2011, Ch. 1, §1.2 and Ch. 3, §3.1.
