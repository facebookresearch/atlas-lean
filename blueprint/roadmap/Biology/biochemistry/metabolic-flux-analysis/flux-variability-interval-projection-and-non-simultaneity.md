# Interval projection and non-simultaneity of flux variability bounds

Over a nonempty compact FBA near-optimal set $\mathcal{F}^*(\gamma)$, each reaction coordinate projects onto the full closed FVA interval $[v_j^{\min}(\gamma), v_j^{\max}(\gamma)]$, optimality is unique if and only if all intervals collapse to points, and the Cartesian product of FVA intervals can strictly exceed $\mathcal{F}^*(\gamma)$.

**Setting.** Let $P = \{v \in \mathbb{R}^r : S v = 0,\ \ell \le v \le u\}$ be a nonempty compact FBA feasible polytope with optimal value $z^*$ and $\gamma$-optimal set $\mathcal{F}^*(\gamma)$ ($\gamma = 1$, or $\gamma \in (0, 1]$ with $z^* \ge 0$).

**Theorem (FVA projection and non-simultaneity).**

1. **Exact coordinate projection:** For every $j \in \{1, \dots, r\}$, the image $\{v_j : v \in \mathcal{F}^*(\gamma)\}$ equals the closed interval $[v_j^{\min}(\gamma), v_j^{\max}(\gamma)]$.
2. **Uniqueness criterion:** $\mathcal{F}^*(1)$ is a singleton if and only if $v_j^{\min}(1) = v_j^{\max}(1)$ for every $j \in \{1, \dots, r\}$.
3. **Bounding box and non-simultaneity:** The $\gamma$-optimal set lies inside the Cartesian product box,

$$\mathcal{F}^*(\gamma) \subseteq \prod_{j=1}^r \bigl[v_j^{\min}(\gamma),\, v_j^{\max}(\gamma)\bigr],$$

and the inclusion can be strict. Explicitly, take three reactions $v = (v_{\mathrm{in}}, v_1, v_2)$ with stoichiometry $v_{\mathrm{in}} - v_1 - v_2 = 0$, box bounds $\ell = (0, 0, 0)$ and $u = (1, 1, 1)$, and objective $c^\top v = v_1 + v_2$. Then $z^* = 1$ and the optimal face is

$$\mathcal{F}^*(1) = \bigl\{(v_{\mathrm{in}}, v_1, v_2) = (1, t, 1 - t) : t \in [0, 1]\bigr\},$$

so both $v_1$ and $v_2$ have FVA range $[0, 1]$, yet the product-box corner $(1, 1, 1)$ violates $v_{\mathrm{in}} - v_1 - v_2 = 0$.

## Depends on

- [Flux variability analysis and optimal FBA face](flux-variability-analysis-optimal-face.md)
- [Feasible flux balance problem attains its optimum](../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/exists-fba-value-eq.md)

## Proof depends on

- [Flux variability analysis and optimal FBA face](flux-variability-analysis-optimal-face.md)
- [Feasible flux balance problem attains its optimum](../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/exists-fba-value-eq.md)

## Sources

- R. Mahadevan and C. H. Schilling, "The effects of alternate optimal solutions in constraint-based genome-scale metabolic models", *Metabolic Engineering* 5(4) (2003), 264–276, Sec. 2.1. <https://doi.org/10.1016/j.ymben.2003.09.002>
- J. D. Orth, I. Thiele, and B. Ø. Palsson, "What is flux balance analysis?", *Nature Biotechnology* 28(3) (2010), 245–248. <https://doi.org/10.1038/nbt.1614>
