# Periodic traveling Stokes waves

A Stokes wave is a steady, spatially periodic, symmetric traveling-wave solution of the two-dimensional irrotational free-boundary gravity water-wave equations moving at constant phase speed $c > 0$.

Let $g > 0$, $\sigma = 0$, $k > 0$, and let $h > 0$ (or $h = +\infty$ for infinite depth). A **periodic traveling Stokes wave** of fundamental wavenumber $k$ (wavelength $L = 2\pi / k$) and phase speed $c > 0$ is a steady traveling solution $(\eta(x - ct), \psi(x - ct))$ of the one-dimensional ($d = 1$) Zakharov–Craig–Sulem pure-gravity water-wave system in the co-moving variable $\xi = x - ct$, satisfying:

1. **Periodicity and symmetry:** $\eta(\xi + L) = \eta(\xi)$ and $\psi'(\xi + L) = \psi'(\xi)$, with $\eta$ even about the crest $\xi = 0$, zero mean $\int_0^L \eta(\xi) \, d\xi = 0$, and strip separation $\inf_\xi (\eta(\xi) + h) > 0$.
2. **Steady Zakharov–Craig–Sulem equations:**

$$
-c \eta' = G(\eta)\psi, \qquad -c \psi' + g\eta + \frac{1}{2}(\psi')^2 - \frac{(G(\eta)\psi + \eta' \psi')^2}{2(1 + (\eta')^2)} = B_0,
$$

for a Bernoulli constant $B_0 \in \mathbb{R}$.

## Remarks

Mapping one period of the fluid domain conformally to a flat strip reformulates the steady Stokes-wave equations as Babenko's nonlocal equation in terms of the periodic Hilbert multiplier (Nguyen and Strauss 2023, Section 2).

## Depends on

- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](../hamiltonian-and-well-posedness/zakharov-craig-sulem-hamiltonian-formulation.md)

## Proof depends on

None.

## Sources

- T. Levi-Civita, *Détermination rigoureuse des ondes permanentes d'ampleur finie*, Math. Ann. 93 (1925), 264–314, [DOI:10.1007/bf01449965](https://doi.org/10.1007/bf01449965).
- H. Q. Nguyen and W. A. Strauss, *Proof of modulational instability of Stokes waves in deep water*, Commun. Pure Appl. Math. 76(5) (2023), 1035–1084, Section 2, [DOI:10.1002/cpa.22073](https://doi.org/10.1002/cpa.22073).
