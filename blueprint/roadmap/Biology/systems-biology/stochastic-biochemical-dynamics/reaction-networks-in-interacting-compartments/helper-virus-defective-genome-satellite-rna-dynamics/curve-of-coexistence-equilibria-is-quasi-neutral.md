# Curve of coexistence equilibria is quasi-neutral

This page concerns the curve of coexistence equilibria of the helper virus–DVG–satellite RNA model at the critical parameter value. It asks whether the equilibria on this curve are isolated and how they behave along the curve.

**Model.** Let $V, S, D \ge 0$ be the densities of a helper virus, its satellite RNA and its defective viral genomes (DVGs) inside a cell, $p \in [0,1]$ the fraction of available viral RNA-dependent RNA polymerase, and $\Omega = 1 - V - S - D$ the free resources. With replication rates $\alpha, \beta, \gamma > 0$ (of the helper virus, the satellite RNA and the DVGs), DVG production fraction $\omega \in (0,1)$, RNA degradation $\varepsilon > 0$, polymerase synthesis $\kappa > 0$ and decay $\varepsilon_p > 0$:

$$\dot V = \alpha(1-\omega)Vp\Omega - \varepsilon V,\quad \dot S = \beta S p\Omega - \varepsilon S,\quad \dot D = (\omega\alpha V + \gamma D)p\Omega - \varepsilon D,\quad \dot p = \kappa V(1-p) - \varepsilon_p p .$$

Let $\alpha(1-\omega) = \beta$ and $\beta > \gamma$. Let $\Gamma$ be the curve of coexistence equilibria (equilibria with $S \neq 0$), a piece of a hyperbola in the $(V,S)$ coordinates inside the plane $D = \frac{\beta\omega}{(\beta-\gamma)(1-\omega)}V$, with $p = 1 - \varepsilon_p/(\kappa V + \varepsilon_p)$, as given by [Conditions for coexistence equilibria](conditions-for-coexistence-equilibria.md).

**Definition.** A curve of equilibria is *quasi-neutral* when its equilibria are not isolated and, at each of its points, the Jacobian matrix of the right-hand side of the system has a zero eigenvalue whose direction (the neutral direction) is tangent to the curve.

**Proposition.** Let $\alpha(1-\omega) = \beta$ and $\beta > \gamma$. Then $\Gamma$ is a quasi-neutral curve of non-isolated equilibria.

## Sources

- Oriol Llopis-Almela, J. Tomas Lazaro, Santiago F. Elena and Josep Sardanyes, "Global bifurcation in a virus, defective genomes, satellite RNAs tripartite system: Breakdown of a coexistence quasi-neutral curve", Chaos, Solitons & Fractals 192 (2025), 116037, <https://doi.org/10.1016/j.chaos.2025.116037>; numbering as in arXiv:2411.00070: the section on the geometry of $\Gamma$, where the Jacobian at any $Q_2 \in \Gamma$ is shown to have a zero eigenvalue tangent to $\Gamma$.
