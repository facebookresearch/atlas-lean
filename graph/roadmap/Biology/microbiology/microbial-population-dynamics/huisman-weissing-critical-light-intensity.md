# Huisman-Weissing critical light intensity rule for phytoplankton competition

In a well-mixed water column, a phytoplankton species converges to the state where light at the bottom equals its critical light intensity, and the species with the lowest critical light intensity wins competition for light.

Let phytoplankton densities $w_j$ in a well-mixed column of depth $z_m$ satisfy $w_j' = w_j\Bigl(\frac{1}{z_m}\int_0^{z_m}p_j(I(z))\,dz - \ell_j\Bigr)$, with light $I(z) = I_{\mathrm{in}}\exp\bigl(-\sum_ik_iw_iz - K_{bg}z\bigr)$, incident intensity $I_{\mathrm{in}} > 0$, absorption coefficients $k_j > 0$, background turbidity $K_{bg} \ge 0$, loss rates $\ell_j > 0$, and increasing growth functions $p_j$ with $p_j(0) = 0$. The critical light intensity $I_{\mathrm{out}, j}^*$ is the light at the bottom at which species $j$ alone has zero net growth.

**Theorem (Huisman and Weissing, 1994).** A single species with $I_{\mathrm{in}}$ large enough to support growth converges to a unique equilibrium at which $I(z_m) = I_{\mathrm{out}, j}^*$. In competition, if $I_{\mathrm{out}, 1}^* < I_{\mathrm{out}, j}^*$ for all $j \ge 2$, every solution with $w_1(0) > 0$ satisfies

$$
\lim_{t \to \infty}w_j(t) = 0 \ (j \ge 2), \qquad \lim_{t \to \infty}I(z_m, t) = I_{\mathrm{out}, 1}^*,
$$

so the species that can reduce light at the bottom to the lowest level displaces all others, the light analogue of Tilman's resource-ratio rule.

## Depends on

None.

## Proof depends on

- [Competitive exclusion in the chemostat](../../../Biology/population-dynamics/chemostat/competitive-exclusion-in-the-chemostat.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Light-limited growth in a well-mixed water column with self-shading (Lambert–Beer law).
2. Single-species equilibrium and the critical light intensity at the bottom.
3. Competitive exclusion by the species with the lowest critical light intensity.

## Sources

- [J. Huisman and F. J. Weissing, *Light-limited growth and competition for light in well-mixed aquatic environments: an elementary model*, Ecology 75 (1994), 507-520](https://doi.org/10.2307/1939554)
