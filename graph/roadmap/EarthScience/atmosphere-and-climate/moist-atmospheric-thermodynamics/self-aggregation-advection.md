# Advective contribution to the self-aggregation variance budget

Wing and Emanuel diagnose convective self-aggregation using differences in column energy across a horizontal domain. Their advective term pairs the energy anomaly in a column with the convergence of energy transport into it.

At a fixed time take a rectangular horizontal domain of positive finite side lengths, periodic in both directions, and heights $0\le z\le Z$ with $Z>0$. For the anelastic model, use one reference density profile $\rho_0:[0,Z]\to(0,\infty)$ for all columns. For each horizontal position $x$ and height $z$, let $T>0$ be temperature, $u\in\mathbb R^2$ horizontal velocity, $q_v\ge 0$ the [vapour mixing ratio](saturation-mixing-ratio-and-specific-humidity.md) and $q_i\ge 0$ the combined mixing ratio of all ice species. Let $c_p>0$ be the isobaric specific heat and $g>0$ gravitational acceleration. Use positive latent heats $L_v$ for vaporization and $L_f$ for fusion. Use the frozen form of moist static energy,

$$
h=c_pT+gz+L_v q_v-L_f q_i.
$$

Write $H(x)$ for column energy and $J(x)$ for its horizontal flux, with the following density weighting:

$$
H(x)=\int_0^Z \rho_0(z)h(x,z)\,dz,\qquad
J(x)=\int_0^Z \rho_0(z)u(x,z)h(x,z)\,dz.
$$

Assume the vertical integrals exist at each $x$, $H$ is integrable over the domain and $J$ is horizontally differentiable. Denote the area average of $H$ by $\bar H$. In the budget for half the squared departure of $H$ from $\bar H$, the **local advective contribution** is

$$
A(x)=-\bigl(H(x)-\bar H\bigr)\,\nabla_x\!\cdot J(x),
$$

where $\nabla_x\!\cdot$ is horizontal divergence.

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md)

## Proof depends on

None.

## Sources

- A. A. Wing and K. A. Emanuel, [*Physical mechanisms controlling self-aggregation of convection in idealized numerical modeling simulations*](https://texmex.mit.edu/pub/emanuel/PAPERS/Wing_Emanuel_2014.pdf), Journal of Advances in Modeling Earth Systems, 14-page PDF with the 2013 citation and acceptance date 15 November 2013, §3, paragraphs 15–16, PDF pp. 3–4 (anelastic model, ice species and periodic domain); §5.1, paragraphs 22–24, PDF pp. 5–6, (2), (3) and the last term of (9) (energy, integrals and diagnostic); §5.3, paragraph 27, PDF p. 7 (application). Here $q_i$ denotes their $q_{\mathrm{ice}}$, not just cloud ice. We specialise the density weight after (3) to a function of height alone, $\rho_0(z)$. The rectangle, integrability and differentiability specify a continuous reading of the diagnostic before spatial and temporal averaging.
- A. A. Wing, K. Emanuel, C. E. Holloway and C. Muller, [*Convective Self-Aggregation in Numerical Simulations: A Review*](https://texmex.mit.edu/pub/emanuel/PAPERS/Wing_etal_2017.pdf), Surveys in Geophysics (2017), §3, PDF p. 11, (1) and the paragraph below it (sign of the transport term and horizontal mean convention).
