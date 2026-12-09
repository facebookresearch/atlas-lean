# Ericksen inequalities for nonnegativity of the Frank–Oseen energy

The Frank–Oseen distortion free-energy density is pointwise nonnegative over all admissible unit-director gradients at a point if and only if the elastic constants satisfy Ericksen's inequalities $2K_1 \ge K_2 + K_{24}$, $K_2 \ge |K_{24}|$, and $K_3 \ge 0$.

**Theorem (Ericksen).** Fix $K_1, K_2, K_3, K_{24} \in \mathbb{R}$. Because $|\mathbf{n}| = 1$ implies $(\nabla\mathbf{n})^{\mathsf{T}} \mathbf{n} = \mathbf{0}$, at any point with $\mathbf{n} = \mathbf{e}_3$ the local gradient tensor $G = \nabla\mathbf{n}$ lies in the six-dimensional space of $3 \times 3$ matrices whose third row vanishes, and the Frank–Oseen density $f_{\mathrm{FO}}(\mathbf{e}_3, G)$ is a quadratic form in the six components $(G_{11}, G_{12}, G_{21}, G_{22}, G_{13}, G_{23})$.

Then $f_{\mathrm{FO}}(\mathbf{e}_3, G) \ge 0$ for every admissible local gradient $G$ if and only if the **Ericksen inequalities** hold:

$$
2 K_1 \ge K_2 + K_{24}, \qquad K_2 \ge |K_{24}|, \qquad K_3 \ge 0.
$$

(Note that $K_2 \ge |K_{24}|$ automatically implies $K_2 \ge 0$, $K_2 + K_{24} \ge 0$, and $K_2 - K_{24} \ge 0$, which with $2K_1 \ge K_2 + K_{24}$ implies $K_1 \ge 0$.) Strict positivity $f_{\mathrm{FO}}(\mathbf{e}_3, G) > 0$ for all nonzero $G$ holds if and only if all three inequalities are strict: $2 K_1 > K_2 + K_{24}$, $K_2 > |K_{24}|$, and $K_3 > 0$.

## Depends on

- [Frank–Oseen elastic free energy of a nematic liquid crystal](frank-oseen-nematic-elastic-free-energy.md)
- [The isotropic elastic energy is nonnegative](../../../Physics/elasticity-and-structures/isotropic-elastic-energy/elastic-energy-nonneg.md)

## Proof depends on

- [Frank–Oseen elastic free energy of a nematic liquid crystal](frank-oseen-nematic-elastic-free-energy.md)
- [The isotropic elastic energy is nonnegative](../../../Physics/elasticity-and-structures/isotropic-elastic-energy/elastic-energy-nonneg.md)

## Sources

- J. L. Ericksen, "Inequalities in liquid crystal theory", *Physics of Fluids* 9 (1966), 1205–1207, [doi:10.1063/1.1761821](https://doi.org/10.1063/1.1761821).
- P.-G. de Gennes and J. Prost, *The Physics of Liquid Crystals*, 2nd ed. (Oxford University Press, 1993), Chapter 3, Section 3.1.2, [ISBN 978-0-19-851785-6](https://global.oup.com/academic/product/the-physics-of-liquid-crystals-9780198517856).
