# Hamilton–Ivey pinching estimate and three-dimensional Ricci pinching

Along three-dimensional Ricci flow on a closed manifold, positive Ricci curvature improves toward constant sectional curvature with $|\operatorname{Ric} - \frac{1}{3} R g|^2 \le C R^{2 - \delta}$, and even without positivity any large negative sectional curvature is forced to be logarithmically smaller than the scalar curvature.

Let $(M^3, g(t))$, $t \in [0, T)$, be a smooth solution of Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ on a compact smooth $3$-dimensional manifold $M^3$ without boundary. Because the Weyl tensor vanishes identically in dimension $3$, the curvature operator $\operatorname{Rm}$ at each point is completely determined by its three ordered eigenvalues $\lambda \ge \mu \ge \nu$, which equal the principal sectional curvatures and satisfy $R = 2(\lambda + \mu + \nu)$.

1. (**Hamilton's $3$-dimensional Ricci-pinching improvement.**) Suppose $\operatorname{Ric}_{g(0)} > 0$ everywhere on $M^3$. Then there exists $\varepsilon > 0$ such that $\operatorname{Ric}_{g(t)} \ge \varepsilon R_{g(t)} g(t)$ is preserved for all $t \in [0, T)$, and there exist constants $\delta \in (0, 1)$ and $C > 0$ depending only on $g(0)$ such that

$$\left|\operatorname{Ric}_{g(t)} - \frac{1}{3} R_{g(t)} g(t)\right|_{g(t)}^2 \le C R_{g(t)}^{2 - \delta} \qquad \text{on } M^3 \times [0, T).$$

2. (**Hamilton–Ivey curvature pinching estimate.**) Assume $g(0)$ is rescaled so that $\inf_{x \in M^3} \nu(x, 0) \ge -1$. Then at every point $(x, t) \in M^3 \times [0, T)$ where $\nu(x, t) < 0$,

$$R(x, t) \ge (-\nu(x, t))\bigl(\log(-\nu(x, t)) + \log(1 + t) - 3\bigr).$$

Consequently, at any finite-time blow-up sequence $(x_k, t_k)$ with $Q_k = |\operatorname{Rm}(x_k, t_k)| \to \infty$, the rescaled lowest sectional curvature satisfies $\liminf_{k \to \infty} Q_k^{-1} \nu(x_k, t_k) \ge 0$, so every smooth Cheeger–Gromov blow-up limit of a closed $3$-dimensional Ricci flow has nonnegative sectional curvature everywhere.

## Depends on

- [Uhlenbeck's moving-frame trick and curvature-operator evolution along Ricci flow](uhlenbeck-trick-and-curvature-evolution.md)
- [Hamilton's tensor and invariant-cone maximum principles](hamilton-tensor-maximum-principle.md)
- [Weyl tensor vanishes in dimension three](../../curvature-of-riemannian-manifolds/weyl-eq-zero-of-finrank-eq-three.md)
- [Hamilton's theorem on three-manifolds with positive Ricci curvature](../ricci-flow-and-perelman-monotonicity/hamilton-three-manifold-theorem.md)

## Proof depends on

- [Uhlenbeck's moving-frame trick and curvature-operator evolution along Ricci flow](uhlenbeck-trick-and-curvature-evolution.md)
- [Hamilton's tensor and invariant-cone maximum principles](hamilton-tensor-maximum-principle.md)
- [Scalar curvature and volume evolution along Ricci flow](../ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)
- [Weyl tensor vanishes in dimension three](../../curvature-of-riemannian-manifolds/weyl-eq-zero-of-finrank-eq-three.md)

## Sources

- R. S. Hamilton, [*Three-manifolds with positive Ricci curvature*](https://doi.org/10.4310/jdg/1214436922), J. Differential Geom. 17 (1982), 255–306, §§9–10, Theorems 9.4 and 10.1.
- T. Ivey, [*Ricci solitons on compact three-manifolds*](https://doi.org/10.1016/0926-2245%2893%2990008-O), Differential Geom. Appl. 3 (1993), 301–307, §2.
- R. S. Hamilton, [*The formation of singularities in the Ricci flow*](https://doi.org/10.4310/SDG.1993.v2.n1.a2), Surveys in Differential Geometry 2 (1995), 7–136, §24, Theorem 24.4.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS Mathematical Surveys and Monographs 110, 2004, Ch. 6, §6.6 and Ch. 9, §9.1, Theorem 9.4.
