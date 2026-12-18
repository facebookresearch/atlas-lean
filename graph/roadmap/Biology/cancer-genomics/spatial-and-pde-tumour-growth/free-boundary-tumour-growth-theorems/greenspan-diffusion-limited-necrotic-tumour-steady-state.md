# Greenspan's theorem on diffusion-limited growth and the steady state of a necrotic multicellular spheroid

A diffusion-limited multicellular spheroid develops a necrotic core once its radius exceeds $R_c = \sqrt{6D(\sigma_\infty - \sigma_n)/A}$, and its growth saturates at a unique finite steady radius instead of continuing exponentially.

Consider a spherical tumour of radius $R(t)$ in which the nutrient concentration $\sigma(r, t)$ is quasi-steady, $D\Delta\sigma = A$ in the living tissue (constant consumption rate $A > 0$, diffusivity $D > 0$), $\sigma = \sigma_\infty$ at $r = R$, cells die where $\sigma$ falls below the necrosis threshold $\sigma_n \in (0, \sigma_\infty)$, and $\sigma_r = 0$ at the boundary $r = R_n(t)$ of the necrotic core. Living cells proliferate at a constant rate and necrotic material disintegrates at a constant rate, and the outer radius evolves by volume conservation as in the source.

**Theorem (Greenspan 1972).** Under the hypotheses above the tumour is fully viable as long as $R \le R_c$, a necrotic core appears exactly when $R$ exceeds

$$
R_c = \sqrt{\frac{6D(\sigma_\infty - \sigma_n)}{A}} ,
$$

and the radius equation has a unique positive equilibrium $R_\infty > R_c$ with a necrotic core, which attracts every solution with positive initial radius; growth therefore saturates. Before necrosis the nutrient profile is $\sigma(r) = \sigma_\infty - A(R^2 - r^2)/(6D)$.

## Depends on

None.

## Proof depends on

- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Quasi-steady nutrient diffusion with consumption and the necrosis threshold in a sphere
2. Critical radius for the onset of necrosis and the necrotic-core boundary as a function of R
3. Volume balance for the outer radius and global stability of the steady necrotic configuration

## Sources

- [H. P. Greenspan, *Models for the Growth of a Solid Tumor by Diffusion*, Stud. Appl. Math. 51 (1972), 317-340](https://doi.org/10.1002/sapm1972514317)
