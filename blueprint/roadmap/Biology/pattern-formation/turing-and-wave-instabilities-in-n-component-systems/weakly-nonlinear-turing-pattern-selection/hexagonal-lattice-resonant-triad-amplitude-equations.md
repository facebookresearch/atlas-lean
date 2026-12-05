# Hexagonal-lattice resonant-triad amplitude equations

Near a two-dimensional isotropic Turing bifurcation at critical wavenumber $k_c > 0$, three wavevectors separated by $2\pi/3$ satisfy the quadratic resonance $\mathbf{k}_1 + \mathbf{k}_2 + \mathbf{k}_3 = \mathbf{0}$, yielding the coupled cubic Stuart–Landau amplitude equations that govern selection between stripes and hexagonal spots.

**Definition.** Fix critical wavenumber $k_c > 0$ and three planar wavevectors $\mathbf{k}_1, \mathbf{k}_2, \mathbf{k}_3 \in \mathbb{R}^2$ with $|\mathbf{k}_j| = k_c$ separated by angles $2\pi / 3$, so $\mathbf{k}_1 + \mathbf{k}_2 + \mathbf{k}_3 = \mathbf{0}$. Expand a weakly nonlinear pattern perturbation as

$$\mathbf{w}(\mathbf{x}, t) = \mathbf{e}_c \sum_{j=1}^3 \bigl(A_j(t)\, e^{i \mathbf{k}_j \cdot \mathbf{x}} + \bar{A}_j(t)\, e^{-i \mathbf{k}_j \cdot \mathbf{x}}\bigr) + \text{higher-order terms},$$

with complex mode amplitudes $A_1, A_2, A_3 \in \mathbb{C}$. Fix real unfolding parameter $\mu \in \mathbb{R}$, quadratic resonance coefficient $\gamma \in \mathbb{R}$, and positive cubic saturation coefficients $g_1 > 0$ (self-saturation) and $g_2 > 0$ (cross-saturation).

The **hexagonal-lattice resonant-triad amplitude equations** are the $D_6 \ltimes \mathbb{T}^2$-equivariant complex ODE system

$$\dot{A}_1 = \mu A_1 + \gamma \bar{A}_2 \bar{A}_3 - \bigl(g_1 |A_1|^2 + g_2 (|A_2|^2 + |A_3|^2)\bigr) A_1,$$

$$\dot{A}_2 = \mu A_2 + \gamma \bar{A}_3 \bar{A}_1 - \bigl(g_1 |A_2|^2 + g_2 (|A_3|^2 + |A_1|^2)\bigr) A_2,$$

$$\dot{A}_3 = \mu A_3 + \gamma \bar{A}_1 \bar{A}_2 - \bigl(g_1 |A_3|^2 + g_2 (|A_1|^2 + |A_2|^2)\bigr) A_3.$$

Pure **stripes (rolls)** have one nonzero amplitude ($|A_1| > 0, A_2 = A_3 = 0$), whereas **hexagons (spots)** have equal amplitudes $|A_1| = |A_2| = |A_3| = R > 0$ and phase sum $\Phi = \arg(A_1 A_2 A_3) \in \{0, \pi\}$.

## Depends on

- [Turing instability](../../turing-patterns-and-diffusion-driven-instability/turing-instability.md)
- [Critical wavenumber squared](../../turing-patterns-and-diffusion-driven-instability/critical-wavenumber-sq.md)
- [Turing pattern branch](../../../../Analysis/partial-differential-equations/bifurcation-of-turing-pattern-branches/turing-pattern-branch.md)

## Proof depends on

None.

## Sources

- M. C. Cross and P. C. Hohenberg, "Pattern formation outside of equilibrium", *Reviews of Modern Physics* 65(3) (1993), 851–1112, Sec. IV.A. <https://doi.org/10.1103/RevModPhys.65.851>
- R. Hoyle, *Pattern Formation: An Introduction to Methods*, Cambridge University Press (2006), Ch. 5, §5.5. <https://doi.org/10.1017/cbo9780511616051>
