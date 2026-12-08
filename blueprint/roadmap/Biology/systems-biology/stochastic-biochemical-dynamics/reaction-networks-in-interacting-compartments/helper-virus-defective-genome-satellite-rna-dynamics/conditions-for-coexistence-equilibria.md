# Conditions for coexistence equilibria

This page concerns the equilibria of the helper virus–DVG–satellite RNA model at which the satellite RNA persists. It asks for which parameters such equilibria exist and where they lie in state space.

**Model.** Let $V, S, D \ge 0$ be the densities of a helper virus, its satellite RNA and its defective viral genomes (DVGs) inside a cell, $p \in [0,1]$ the fraction of available viral RNA-dependent RNA polymerase, and $\Omega = 1 - V - S - D$ the free resources. With replication rates $\alpha, \beta, \gamma > 0$ (of the helper virus, the satellite RNA and the DVGs), DVG production fraction $\omega \in (0,1)$, RNA degradation $\varepsilon > 0$, polymerase synthesis $\kappa > 0$ and decay $\varepsilon_p > 0$:

$$\dot V = \alpha(1-\omega)Vp\Omega - \varepsilon V,\quad \dot S = \beta S p\Omega - \varepsilon S,\quad \dot D = (\omega\alpha V + \gamma D)p\Omega - \varepsilon D,\quad \dot p = \kappa V(1-p) - \varepsilon_p p .$$

An equilibrium is a state where all four right-hand sides vanish. A coexistence equilibrium is an equilibrium with $S \neq 0$ in the interior of the region $\mathcal U = \{V, S, D \ge 0,\ 0 \le p \le 1,\ V + S + D \le 1\}$.

**Proposition.** *Coexistence equilibria* ($S \neq 0$) exist only if
$$\alpha(1-\omega) = \beta \quad\text{and}\quad \beta > \gamma ;$$
then they form a curve $\Gamma$ (a piece of a hyperbola in the $(V,S)$ coordinates) inside the plane $D = \frac{\beta\omega}{(\beta-\gamma)(1-\omega)}V$, with $p = 1 - \varepsilon_p/(\kappa V + \varepsilon_p)$.

## Expansion

Coexistence of satellite and helper requires exact equality of their effective replication rates, which is why it occurs only on a codimension-one parameter set and as a continuum of equilibria.

## Sources

- Oriol Llopis-Almela, J. Tomas Lazaro, Santiago F. Elena and Josep Sardanyes, "Global bifurcation in a virus, defective genomes, satellite RNAs tripartite system: Breakdown of a coexistence quasi-neutral curve", Chaos, Solitons & Fractals 192 (2025), 116037, <https://doi.org/10.1016/j.chaos.2025.116037>; numbering as in arXiv:2411.00070: Proposition (Coexistence equilibrium points) and the remark after it that $\Gamma$ is a piece of hyperbola in the plane $\Pi_{DV}$.
