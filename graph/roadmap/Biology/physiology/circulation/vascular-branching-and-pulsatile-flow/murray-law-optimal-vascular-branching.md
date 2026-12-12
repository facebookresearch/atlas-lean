# Murray's law of optimal vascular branching

This node covers C. D. Murray's optimal vascular branching theorem (1926) minimizing combined viscous pumping power and metabolic blood-volume maintenance cost across an arterial or bronchial bifurcation. For laminar Poiseuille flow of volumetric rate $Q > 0$ through a cylindrical vessel of length $L > 0$, radius $r > 0$, and viscosity $\mu > 0$, the hydrodynamic power dissipated against viscous resistance is $P_{\mathrm{visc}} = \frac{8 \mu L}{\pi r^4} Q^2$, while the metabolic cost of maintaining blood and vessel volume is proportional to volume, $P_{\mathrm{met}} = b\,\pi r^2 L$ ($b > 0$). Minimizing total power $P(r) = \frac{8\mu L}{\pi r^4} Q^2 + b\pi r^2 L$ over $r > 0$ yields the unique optimal radius–flow scaling $Q = k\, r^3$ with $k = \frac{\pi}{4}\sqrt{b/\mu}$ (constant wall shear stress $\tau_w$ across the entire tree). By volumetric flow conservation $Q_0 = Q_1 + Q_2$ at a bifurcation from parent radius $r_0$ to daughter radii $r_1, r_2$, Murray's cube law follows immediately:

$$
r_0^3 = r_1^3 + r_2^3,
$$

and minimizing total power over the bifurcation junction position in the plane yields the exact optimal branching angles $\cos\theta_1 = \frac{r_0^4 + r_1^4 - r_2^4}{2 r_0^2 r_1^2}$ and $\cos(\theta_1 + \theta_2) = \frac{r_0^4 - r_1^4 - r_2^4}{2 r_1^2 r_2^2}$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Variational minimization of total vascular cost $P(r) = \frac{8\mu L}{\pi r^4} Q^2 + b\pi r^2 L$ proving strict convexity in $r > 0$, the exact cube scaling $Q \propto r^3$, and invariance of wall shear stress $\tau_w$.
2. Deduction of Murray's cube law $r_0^3 = r_1^3 + r_2^3$ (and generalized $n$-way $r_0^3 = \sum_i r_i^3$) from flow conservation.
3. Planar Fermat–Torricelli geometric minimization over the junction point proving Murray's exact optimal arterial branching-angle formulas.

## Sources

- C. D. Murray, "The physiological principle of minimum work. I. The vascular system and the cost of blood volume", *Proceedings of the National Academy of Sciences* 12 (1926), 207–214.
- C. D. Murray, "The physiological principle of minimum work applied to the angle of branching of arteries", *Journal of General Physiology* 9 (1926), 835–841.
