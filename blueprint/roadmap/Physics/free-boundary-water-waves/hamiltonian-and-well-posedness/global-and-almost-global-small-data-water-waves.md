# Wu's almost-global 2D and global 3D small-data gravity water-wave theorems

Because infinite-depth gravity water waves have no three-wave resonances, quadratic nonlinearities can be eliminated by a normal-form transformation, yielding almost-global existence in two dimensions and global existence with linear dispersive decay in three dimensions for small, smooth, localized initial data.

**Theorem (Wu).** Consider the irrotational infinite-depth gravity water-wave problem ($\sigma = 0$, $g > 0$) in horizontal dimension $d \in \{1, 2\}$ (corresponding to 2D and 3D fluid domains $\Omega_t \subset \mathbb{R}^{d+1}$) with smooth, localized initial data of size $\varepsilon > 0$ in weighted Sobolev spaces.

1. **Two-dimensional fluid ($d = 1$, almost-global well-posedness):** There exist constants $\varepsilon_0 > 0$ and $c > 0$ such that for all $0 < \varepsilon \le \varepsilon_0$, the unique smooth solution exists on an exponentially long time interval $[0, T_\varepsilon]$ with $T_\varepsilon \ge \exp(c / \varepsilon)$.
2. **Three-dimensional fluid ($d = 2$, global well-posedness):** There exists $\varepsilon_0 > 0$ such that for all $0 < \varepsilon \le \varepsilon_0$, the unique smooth solution exists globally for all $t \in [0, \infty)$ and obeys the linear $O((1 + t)^{-1})$ pointwise dispersive decay rate of three-dimensional gravity waves.

## Depends on

- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Rayleigh–Taylor sign condition for gravity water waves](rayleigh-taylor-sign-condition-for-gravity-waves.md)

## Proof depends on

- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Rayleigh–Taylor sign condition for gravity water waves](rayleigh-taylor-sign-condition-for-gravity-waves.md)

## Expansion

A complete expansion splits this node into: (1) local well-posedness of the infinite-depth water-wave problem in Sobolev spaces (Wu 1997, 1999); (2) normal-form coordinate transformation eliminating non-resonant quadratic terms without derivative loss; (3) Klainerman vector-field commutation and weighted Sobolev energy hierarchies for the resulting cubic remainder; and (4) dispersive $(1 + t)^{-d/2}$ pointwise decay estimates for the linear propagator $e^{\pm \mathrm{i} t \sqrt{g|D|}}$, giving cubic-remainder decay $(1 + t)^{-1}$ in 2D (logarithmically divergent, closing up to $T_\varepsilon \ge e^{c/\varepsilon}$) and $(1 + t)^{-2}$ in 3D (integrable on $[0, \infty)$, closing globally).

## Sources

- S. Wu, *Almost global wellposedness of the 2-D full water wave problem*, Invent. Math. 177(1) (2009), 45–135, Theorem 1.1, [DOI:10.1007/s00222-009-0176-8](https://doi.org/10.1007/s00222-009-0176-8).
- S. Wu, *Global wellposedness of the 3-D full water wave problem*, Invent. Math. 184(1) (2011), 125–220, Theorem 1.1, [DOI:10.1007/s00222-010-0288-1](https://doi.org/10.1007/s00222-010-0288-1).
