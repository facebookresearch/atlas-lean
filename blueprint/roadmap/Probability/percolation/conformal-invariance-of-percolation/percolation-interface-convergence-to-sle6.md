# Convergence of the critical percolation exploration interface to $\mathrm{SLE}_6$

As the mesh $\delta \downarrow 0$, the critical triangular-lattice site percolation exploration interface between two boundary points of a Jordan domain converges weakly as a curve to chordal $\mathrm{SLE}_6$.

Let $(D; a, b)$ be a bounded Jordan domain with two distinct boundary points $a, b \in \partial D$, and let $\gamma_\delta$ be the critical ($p = 1/2$) triangular-lattice site percolation exploration interface from $a_\delta$ to $b_\delta$ in lattice approximations $D_\delta$. Then as $\delta \downarrow 0$, the law of $\gamma_\delta$ converges weakly (both in the Carathéodory hull/Loewner driving-function topology and in the uniform metric on unparameterized curves modulo monotone reparameterization) to the chordal $\mathrm{SLE}_6$ trace in $(D; a, b)$.

## Depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Locality of $\mathrm{SLE}_6$ and restriction property of $\mathrm{SLE}_{8/3}$](../schramm-loewner-evolution/sle-locality-and-restriction-properties.md)
- [Smirnov's theorem: conformal invariance of critical planar percolation](smirnov-cardy-formula-conformal-invariance.md)

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Bxp triangular of square](../crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](../schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)
- [Locality of $\mathrm{SLE}_6$ and restriction property of $\mathrm{SLE}_{8/3}$](../schramm-loewner-evolution/sle-locality-and-restriction-properties.md)
- [Smirnov's theorem: conformal invariance of critical planar percolation](smirnov-cardy-formula-conformal-invariance.md)

## Expansion

Break the Smirnov / Camia–Newman interface convergence theorem into three steps:
1. **Driving-function tightness:** use RSW crossing estimates (Aizenman–Burchard tortuosity bounds) to establish tightness of both the discrete Loewner driving functions $W_t^\delta$ and the unparameterized curves $\gamma_\delta$.
2. **Martingale identification via Cardy's formula:** apply Smirnov's theorem to the slit domains $D_\delta \setminus \gamma_\delta([0, t])$ to show that any subsequential limit of the driving function makes Cardy's observable a martingale.
3. **Identification of $\kappa = 6$:** deduce from the martingale identity and Itô's formula (or Schramm's characterization plus locality) that the unique limit is chordal $\mathrm{SLE}_6$.

## Sources

- F. Camia and C. M. Newman, *Critical percolation exploration path and $\mathrm{SLE}_6$: a proof of convergence*, Probab. Theory Related Fields 139 (2007), 473–519, Theorem 5, [Springer](https://doi.org/10.1007/s00440-006-0049-7).
- S. Smirnov, *Critical percolation in the plane*, C. R. Acad. Sci. Paris Sér. I Math. 333 (2001), 239–244, [DOI](https://doi.org/10.1016/S0764-4442(01)01991-7).
