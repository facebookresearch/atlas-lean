# Open-boundary self-limiting assembly energy and shape-relaxing frustration model

Open-boundary assemblies limited in $d_L$ of their $D$ dimensions are governed well above the aggregation threshold by minimizing the per-subunit energy $\epsilon(W) = -\epsilon_0 + \Sigma/W + \epsilon_{\mathrm{ex}}(W)$, where shape relaxation lets $\epsilon_{\mathrm{ex}}(W)$ saturate to a finite bulk excess energy $\epsilon_\infty$.

**Definition (Hagan–Grason open-boundary and shape-relaxation model).** Consider an open-boundary aggregate limited in $d_L$ of its $D$ spatial directions (for example $d_L = 2$ for one-dimensional filaments or fibers, and $d_L = 1$ for finite-thickness two-dimensional slabs or sheets), characterized by a self-limiting dimension $W > 0$.

**1. (Open-boundary per-subunit energy.)** With bare interior cohesive energy $-\epsilon_0$, open-boundary surface energy parameter $\Sigma > 0$ (absorbing boundary geometry factors), and monotonically increasing excess energy $\epsilon_{\mathrm{ex}}(W)$ saturating to $\epsilon_{\mathrm{ex}}(W \to \infty) = \epsilon_\infty < \infty$, the per-subunit energy is (Hagan and Grason 2021, Section III.B.1, Eq. (46))

$$
\epsilon(W) = -\epsilon_0 + \frac{\Sigma}{W} + \epsilon_{\mathrm{ex}}(W).
$$

Well above the critical aggregation concentration, the equilibrium self-limiting dimension $W^*$ minimizes $\epsilon(W)$.

**2. (Heuristic shape-relaxing frustration energy.)** Modeling generalized inter-element packing strain by $\delta(f, W) \approx f(s) W^\eta$ with stiffness $k > 0$ and shape-deformation cost $\frac{1}{2} C (s - s_0)^2$ ($C > 0$) away from a misfitting preferred shape $s_0 \neq 0$ (where $f(s) \approx s^\mu$ vanishes upon flattening $s \to 0$) yields (Hagan and Grason 2021, Section III.B.3, Eqs. (59)–(61))

$$
\epsilon_{\mathrm{ex}}(W) \approx \frac{k}{2} \delta^2(f, W) + \frac{C}{2} (s - s_0)^2,
$$

with asymptotic flattened-bulk excess energy $\epsilon_\infty = \frac{1}{2} C s_0^2$.

## Depends on

- [Geometrically frustrated self-assembly free-energy density](geometrically-frustrated-assembly-free-energy-density.md)
- [Cohesive saturation concentration and two-state critical aggregation threshold](cohesive-saturation-and-assembly-threshold.md)

## Proof depends on

None.

## Sources

- M. F. Hagan and G. M. Grason, "Equilibrium mechanisms of self-limiting assembly", *Reviews of Modern Physics* 93 (2021), 025008, Section III.B.1 Eq. (46) and Section III.B.3 Eqs. (59)–(61), [doi:10.1103/RevModPhys.93.025008](https://doi.org/10.1103/RevModPhys.93.025008).
