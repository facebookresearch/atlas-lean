# Extinction of all RNAs below the critical rate

This page concerns the helper virus–DVG–satellite RNA model when the replication rate of the helper lies below the critical value at which its effective rate equals that of the satellite. It asks where orbits end up when they start with all species present.

**Model.** Let $V, S, D \ge 0$ be the densities of a helper virus, its satellite RNA and its defective viral genomes (DVGs) inside a cell, $p \in [0,1]$ the fraction of available viral RNA-dependent RNA polymerase, and $\Omega = 1 - V - S - D$ the free resources. With replication rates $\alpha, \beta, \gamma > 0$ (of the helper virus, the satellite RNA and the DVGs), DVG production fraction $\omega \in (0,1)$, RNA degradation $\varepsilon > 0$, polymerase synthesis $\kappa > 0$ and decay $\varepsilon_p > 0$:

$$\dot V = \alpha(1-\omega)Vp\Omega - \varepsilon V,\quad \dot S = \beta S p\Omega - \varepsilon S,\quad \dot D = (\omega\alpha V + \gamma D)p\Omega - \varepsilon D,\quad \dot p = \kappa V(1-p) - \varepsilon_p p .$$

Let $\alpha^* = \beta/(1-\omega)$ be the critical replication rate of the helper virus, so that $\alpha^*(1-\omega) = \beta$, and let $\mu = \alpha - \alpha^*$ be the distance of $\alpha$ to it. Let $\mathcal U = \{V, S, D \ge 0,\ 0 \le p \le 1,\ V + S + D \le 1\}$; its interior is the set of states where all these inequalities are strict. An equilibrium is a state where all four right-hand sides vanish. A satellite-free equilibrium $Q_1$ is an equilibrium $(V_1, 0, D_1, p_1)$ with $V_1 \neq 0$, and the origin is the state $V = S = D = p = 0$. The $\omega$-limit set of an orbit is the set of points that the orbit approaches along some sequence of times tending to $+\infty$; in this name, $\omega$ labels the set and is not the DVG production fraction.

**Theorem.** Let $\mu < 0$. Assume, as the source does on numerical evidence, that every $\omega$-limit set of an orbit in the interior of $\mathcal U$ is a satellite-free equilibrium $Q_1$ or the origin. Then every orbit starting in the interior of $\mathcal U$ converges to the origin (extinction of all three RNAs).

## Sources

- Oriol Llopis-Almela, J. Tomas Lazaro, Santiago F. Elena and Josep Sardanyes, "Global bifurcation in a virus, defective genomes, satellite RNAs tripartite system: Breakdown of a coexistence quasi-neutral curve", Chaos, Solitons & Fractals 192 (2025), 116037, <https://doi.org/10.1016/j.chaos.2025.116037>; numbering as in arXiv:2411.00070: the proposition on the $\omega$-limit of orbits for $\mu < 0$ (Section Dynamics for $\mu < 0$).
