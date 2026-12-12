# Runaway coarsening without frustration (hypothesis-removal check)

Setting the excess energy to zero ($c = 0$) in the power-law frustrated-assembly free-energy density leaves $\epsilon_{\mathrm{unfrust}}(W) = -\epsilon_0 + \Sigma/W$ with strictly negative derivative $-\Sigma/W^2 < 0$ for all $W > 0$, eliminating any finite minimizer and driving coarsening $W \to +\infty$.

**Theorem (Unfrustrated short-range cohesive limit).** Fix $\Sigma > 0$ and $\epsilon_0 \in \mathbb{R}$, set the excess frustration energy to zero ($c = 0$) in the assembly free-energy density $\epsilon(W) = -\epsilon_0 + \frac{\Sigma}{W} + c W^\alpha$, and consider $g_0(W) = \frac{\Sigma}{W}$ on $(0, \infty)$.

**1. (Strict monotonicity.)** For every $W \in (0, \infty)$,

$$
g_0'(W) = -\frac{\Sigma}{W^2} < 0,
$$

so $g_0$ is strictly decreasing on $(0, \infty)$: for all $0 < W_1 < W_2$, $g_0(W_2) < g_0(W_1)$.

**2. (Non-existence of a finite equilibrium width.)** The function $g_0$ has no critical point and no local or global minimizer on $(0, \infty)$; its infimum $\inf_{W > 0} g_0(W) = \lim_{W \to +\infty} \frac{\Sigma}{W} = 0$ is unattained at any finite $W > 0$. Consequently, within this model, $c > 0$ is necessary for a finite equilibrium width; without it, the boundary term drives coarsening $W \to +\infty$.

## Depends on

- [Geometrically frustrated self-assembly free-energy density](geometrically-frustrated-assembly-free-energy-density.md)

## Proof depends on

- [Geometrically frustrated self-assembly free-energy density](geometrically-frustrated-assembly-free-energy-density.md)

## Sources

- M. F. Hagan and G. M. Grason, "Equilibrium mechanisms of self-limiting assembly", *Reviews of Modern Physics* 93 (2021), 025008, Section II.A.2 and Section III.B.1, [doi:10.1103/RevModPhys.93.025008](https://doi.org/10.1103/RevModPhys.93.025008).
- G. M. Grason, "Perspective: Geometrically frustrated assemblies", *The Journal of Chemical Physics* 145 (2016), 110901, Section II.A–B, [doi:10.1063/1.4962629](https://doi.org/10.1063/1.4962629).
