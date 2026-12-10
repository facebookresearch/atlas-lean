# Invariant plane at the critical replication rate

This page concerns the helper virus–DVG–satellite RNA model at the critical parameter value where the effective replication rate of the helper equals that of the satellite. It asks whether a certain plane in state space is preserved by the flow.

**Model.** Let $V, S, D \ge 0$ be the densities of a helper virus, its satellite RNA and its defective viral genomes (DVGs) inside a cell, $p \in [0,1]$ the fraction of available viral RNA-dependent RNA polymerase, and $\Omega = 1 - V - S - D$ the free resources. With replication rates $\alpha, \beta, \gamma > 0$ (of the helper virus, the satellite RNA and the DVGs), DVG production fraction $\omega \in (0,1)$, RNA degradation $\varepsilon > 0$, polymerase synthesis $\kappa > 0$ and decay $\varepsilon_p > 0$:

$$\dot V = \alpha(1-\omega)Vp\Omega - \varepsilon V,\quad \dot S = \beta S p\Omega - \varepsilon S,\quad \dot D = (\omega\alpha V + \gamma D)p\Omega - \varepsilon D,\quad \dot p = \kappa V(1-p) - \varepsilon_p p .$$

A set of states is invariant when every orbit that starts in it stays in it for all time.

**Proposition.** Let $\alpha(1-\omega) = \beta$ and $\beta > \gamma$, and let $\Pi_{DV}$ be the plane $D = \frac{\beta\omega}{(\beta-\gamma)(1-\omega)}V$. In this case the plane is invariant.

## Sources

- Oriol Llopis-Almela, J. Tomas Lazaro, Santiago F. Elena and Josep Sardanyes, "Global bifurcation in a virus, defective genomes, satellite RNAs tripartite system: Breakdown of a coexistence quasi-neutral curve", Chaos, Solitons & Fractals 192 (2025), 116037, <https://doi.org/10.1016/j.chaos.2025.116037>; numbering as in arXiv:2411.00070: the proposition stating that the plane $\Pi_{DV}$ is invariant by the flow.
