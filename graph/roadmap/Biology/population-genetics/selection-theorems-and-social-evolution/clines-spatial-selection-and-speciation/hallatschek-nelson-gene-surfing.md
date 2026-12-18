# Hallatschek–Nelson gene surfing in expanding populations

In a population expanding as a travelling front, the fixation probability of a neutral mutation depends on where it arises. In the comoving frame the neutral-fraction dynamics conserve a weighted mean whose weight is $C^2e^{v\xi/D}$ for population density $C$, and Hallatschek and Nelson read fixation probabilities off this ancestral density.

In the frame $\xi = x - vt$ moving with the front ($v, D > 0$), let the population density be a fixed $C^1$ profile $C$ on $(-\infty, \xi_c]$ with $0 < C \le K$, and let a neutral labelled fraction $f(\xi, t) \in [0,1]$ obey $\partial_tf = Df'' + (v + 2DC'/C)f'$, the backward equation of the ancestral-lineage diffusion, with the no-flux condition $f'(\xi_c) = 0$ at the cutoff $\xi_c$.

**Theorem (Hallatschek and Nelson, 2008).** Under the hypotheses above, $\rho(\xi) = C(\xi)^2e^{v\xi/D}$ is the speed density of the lineage diffusion, it is integrable on $(-\infty, \xi_c]$, and for every solution the weighted mean

$$
\bar f(t) = \frac{\int_{-\infty}^{\xi_c}\rho(\xi)\,f(\xi, t)\,d\xi}{\int_{-\infty}^{\xi_c}\rho(\xi)\,d\xi}
$$

is constant in time. This conservation identity is a statement about the deterministic equation. In the source's neutral-ancestry interpretation (its remark on the fixation probability of a single individual), the fixation probability of an individual at $\xi$ is the stationary ancestral density divided by the population density, normalized, which gives $u(\xi) = C(\xi)e^{v\xi/D}/\int\rho$. For the fronts computed numerically in the source, the stationary ancestral distributions are bell-shaped, with peaks inside the front and widths that vary with the front.

## Depends on

None.

## Proof depends on

- [Scale density of a one-dimensional diffusion](../../diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-density.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Comoving lineage diffusion, its backward equation and the no-flux cutoff.
2. Speed density $C^2e^{v\xi/D}$ from the scale density and conservation of the weighted mean.
3. The source's single-individual interpretation as ancestral density over population density.

## Sources

- [O. Hallatschek and D. R. Nelson, *Gene surfing in expanding populations*, Theor. Popul. Biol. 73 (2008), 158–170](https://doi.org/10.1016/j.tpb.2007.08.008)
