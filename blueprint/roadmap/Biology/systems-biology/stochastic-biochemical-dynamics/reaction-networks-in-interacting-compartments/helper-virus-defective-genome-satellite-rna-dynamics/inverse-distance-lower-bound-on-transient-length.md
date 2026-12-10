# Inverse-distance lower bound on transient length

This page concerns how long orbits of the helper virus–DVG–satellite RNA model stay near the remnant of the coexistence curve when the helper replication rate lies slightly below its critical value. The time is measured by how long the resource term stays between two thresholds.

**Model.** Let $V, S, D \ge 0$ be the densities of a helper virus, its satellite RNA and its defective viral genomes (DVGs) inside a cell, $p \in [0,1]$ the fraction of available viral RNA-dependent RNA polymerase, and $\Omega = 1 - V - S - D$ the free resources. With replication rates $\alpha, \beta, \gamma > 0$ (of the helper virus, the satellite RNA and the DVGs), DVG production fraction $\omega \in (0,1)$, RNA degradation $\varepsilon > 0$, polymerase synthesis $\kappa > 0$ and decay $\varepsilon_p > 0$:

$$\dot V = \alpha(1-\omega)Vp\Omega - \varepsilon V,\quad \dot S = \beta S p\Omega - \varepsilon S,\quad \dot D = (\omega\alpha V + \gamma D)p\Omega - \varepsilon D,\quad \dot p = \kappa V(1-p) - \varepsilon_p p .$$

Let $\alpha^* = \beta/(1-\omega)$ be the critical replication rate of the helper virus, and let $\mu = \alpha - \alpha^*$ be the distance of $\alpha$ to it. Let $\mathcal U = \{V, S, D \ge 0,\ 0 \le p \le 1,\ V + S + D \le 1\}$; its interior is the set of states where all these inequalities are strict. Let $\mu < 0$ and assume, as the source does on numerical evidence, that every $\omega$-limit set of an orbit in the interior of $\mathcal U$ is an equilibrium with $S = 0$ and $V \neq 0$, or the origin. (The $\omega$-limit set of an orbit is the set of points that the orbit approaches along some sequence of times tending to $+\infty$; here $\omega$ labels the set and is not the DVG fraction.) Under this assumption orbits starting in the interior of $\mathcal U$ converge to the origin, as shown in [Extinction of all RNAs below the critical rate](extinction-of-all-rnas-below-the-critical-rate.md), so for such an orbit the following times are well defined. Let $\tau_1$ be the least time after which $p\Omega < \varepsilon/\beta$ for good, and, if the set of times $t < \tau_1$ at which $p\Omega$ equals $\varepsilon/\beta$ or $\varepsilon/(\alpha(1-\omega))$ is nonempty, let $\tau_0$ be its supremum. Here $V(t)$ and $S(t)$ are the values of $V$ and $S$ along the orbit at time $t$.

**Theorem.** Let $\mu < 0$, and let an orbit start in the interior of $\mathcal U$, with $\tau_1$ defined as above and with $\tau_0$ defined (that is, the set of times above is nonempty). If moreover $S(0), V(0) \ne 0$, then
$$\tau_1 - \tau_0 > \frac{\tilde K\alpha}{\varepsilon}\,\frac{1}{|\mu|}, \qquad \tilde K = \max\Big\{\log\frac{V(\tau_0)}{V(\tau_1)},\ \log\frac{S(\tau_1)}{S(\tau_0)}\Big\} > 0.$$

## Expansion

Perturbing $\alpha$ away from $\alpha^*$ destroys the curve $\Gamma$ of coexistence equilibria that exists at $\alpha = \alpha^*$ (a global, non-local bifurcation), but the slow drift of $S/V$ at rate proportional to $|\mu|$ near the ghost of $\Gamma$ produces long bottleneck transients whose duration scales like $|\mu|^{-1}$.

The source reads this result as a scaling law for transients, $\tau \sim |\mu|^{-1}$, treating $\tilde K$ as independent of $\mu$ (it depends on the orbit through the values of $V$ and $S$ at $\tau_0$ and $\tau_1$).

## Sources

- Oriol Llopis-Almela, J. Tomas Lazaro, Santiago F. Elena and Josep Sardanyes, "Global bifurcation in a virus, defective genomes, satellite RNAs tripartite system: Breakdown of a coexistence quasi-neutral curve", Chaos, Solitons & Fractals 192 (2025), 116037, <https://doi.org/10.1016/j.chaos.2025.116037>; numbering as in arXiv:2411.00070: Proposition ($p\,\Omega(x)$ scaling-law for $\mu<0$) (Section Dynamics for $\mu < 0$).
