# No periodic orbits in the virus–DVG–satRNA model

This page concerns the long-time behaviour of the within-cell model of a helper virus, its defective viral genomes and a satellite RNA. It asks whether orbits of the model can be periodic inside the region where the densities make biological sense.

**Model.** Let $V, S, D \ge 0$ be the densities of a helper virus, its satellite RNA and its defective viral genomes (DVGs) inside a cell, $p \in [0,1]$ the fraction of available viral RNA-dependent RNA polymerase, and $\Omega = 1 - V - S - D$ the free resources. With replication rates $\alpha, \beta, \gamma > 0$ (of the helper virus, the satellite RNA and the DVGs), DVG production fraction $\omega \in (0,1)$, RNA degradation $\varepsilon > 0$, polymerase synthesis $\kappa > 0$ and decay $\varepsilon_p > 0$:

$$\dot V = \alpha(1-\omega)Vp\Omega - \varepsilon V,\quad \dot S = \beta S p\Omega - \varepsilon S,\quad \dot D = (\omega\alpha V + \gamma D)p\Omega - \varepsilon D,\quad \dot p = \kappa V(1-p) - \varepsilon_p p .$$

The biologically relevant region is the set $\mathcal U = \{V, S, D \ge 0,\ 0 \le p \le 1,\ V + S + D \le 1\}$. A periodic orbit is a non-constant solution that returns to its initial state after some time $T > 0$.

**Theorem.** There are no periodic orbits in the biologically relevant region.

## Sources

- Oriol Llopis-Almela, J. Tomas Lazaro, Santiago F. Elena and Josep Sardanyes, "Global bifurcation in a virus, defective genomes, satellite RNAs tripartite system: Breakdown of a coexistence quasi-neutral curve", Chaos, Solitons & Fractals 192 (2025), 116037, <https://doi.org/10.1016/j.chaos.2025.116037>; numbering as in arXiv:2411.00070: the proposition on the non-existence of periodic orbits.
