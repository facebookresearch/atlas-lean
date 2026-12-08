# Condition for satellite-free equilibria

This page concerns the equilibria of the helper virus–DVG–satellite RNA model where the satellite RNA is absent but the helper virus is present. It asks which parameters allow such equilibria and what value the resource term takes there.

**Model.** Let $V, S, D \ge 0$ be the densities of a helper virus, its satellite RNA and its defective viral genomes (DVGs) inside a cell, $p \in [0,1]$ the fraction of available viral RNA-dependent RNA polymerase, and $\Omega = 1 - V - S - D$ the free resources. With replication rates $\alpha, \beta, \gamma > 0$ (of the helper virus, the satellite RNA and the DVGs), DVG production fraction $\omega \in (0,1)$, RNA degradation $\varepsilon > 0$, polymerase synthesis $\kappa > 0$ and decay $\varepsilon_p > 0$:

$$\dot V = \alpha(1-\omega)Vp\Omega - \varepsilon V,\quad \dot S = \beta S p\Omega - \varepsilon S,\quad \dot D = (\omega\alpha V + \gamma D)p\Omega - \varepsilon D,\quad \dot p = \kappa V(1-p) - \varepsilon_p p .$$

An equilibrium is a state where all four right-hand sides vanish. A satellite-free equilibrium is an equilibrium with $S = 0$.

**Proposition.** *Satellite-free equilibria* $Q_1 = (V_1, 0, D_1, p_1)$ with $V_1 \neq 0$ (other than the origin, which is an equilibrium for all parameters) require $\alpha(1-\omega) > \max\{\gamma,\varepsilon\}$; at such an equilibrium $p_1(1 - V_1 - D_1) = \varepsilon/(\alpha(1-\omega))$.

## Sources

- Oriol Llopis-Almela, J. Tomas Lazaro, Santiago F. Elena and Josep Sardanyes, "Global bifurcation in a virus, defective genomes, satellite RNAs tripartite system: Breakdown of a coexistence quasi-neutral curve", Chaos, Solitons & Fractals 192 (2025), 116037, <https://doi.org/10.1016/j.chaos.2025.116037>; numbering as in arXiv:2411.00070: Proposition (SatRNA extinction equilibrium points) and its proof.
