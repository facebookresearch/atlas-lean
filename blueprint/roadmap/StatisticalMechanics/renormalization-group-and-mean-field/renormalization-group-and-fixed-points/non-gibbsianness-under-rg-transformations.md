# Non-Gibbsianness of renormalized low-temperature Ising measures

Applying standard real-space block-spin transformations such as decimation or Kadanoff majority rule to a low-temperature 2D Ising Gibbs measure can yield a renormalized measure that fails quasilocality and is therefore not a Gibbs measure for any uniformly summable potential.

Let $\mu_\beta^+$ be the plus-phase infinite-volume Gibbs measure of the zero-field nearest-neighbor Ising model on $\mathbb{Z}^2$ at inverse temperature $\beta > 0$, and let $T_{\mathrm{dec}}$ be the $b = 2$ decimation map on $\{-1, +1\}^{\mathbb{Z}^2}$ restricting configurations to the even sublattice $(2\mathbb{Z})^2$ (identifying $(2\mathbb{Z})^2 \cong \mathbb{Z}^2$). Let $\mu'_\beta = \mu_\beta^+ \circ T_{\mathrm{dec}}^{-1}$ be the renormalized image measure.

**Theorem (van Enter–Fernández–Sokal, 1993).** There exists $\beta_0 < \infty$ such that for every $\beta > \beta_0$:

1. (Essential discontinuity / failure of quasilocality.) There exists a special renormalized configuration $\eta^{\mathrm{alt}} \in \{-1, +1\}^{\mathbb{Z}^2}$ (the alternating checkerboard configuration) such that the single-site conditional probability

$$
\mu'_\beta\big(\sigma'_0 = +1 \mid \sigma'_{\Lambda \setminus \{0\}} = \eta^{\mathrm{alt}}_{\Lambda \setminus \{0\}},\; \sigma'_{\Lambda^c} = \zeta\big)
$$

takes strictly separated limits as $\Lambda \uparrow \mathbb{Z}^2$ when the exterior boundary $\zeta$ is chosen all-$+$ versus all-$-$.

2. (Non-Gibbsianness.) Consequently, $\mu'_\beta$ is not quasilocal and therefore cannot be a DLR Gibbs measure for any uniformly absolutely summable interaction potential $\Phi$.

This theorem shows that real-space Kadanoff RG maps are not globally defined on the Banach space of uniformly summable interactions throughout the phase-coexistence regime: the internal (undecimated) spins undergo a phase transition conditioned on the alternating renormalized configuration.

## Depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): Kadanoff block-spin / decimation RG transformation
- [Existence of the Ising phase transition](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md): existence of the low-temperature Ising phase transition on $\mathbb{Z}^2$

## Proof depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): pushforward definition of the decimated measure $\mu'_\beta$
- [Existence of the Ising phase transition](../../gibbs-states-and-phase-transitions/phase-transition-of-the-ising-model/ising-phase-transition-of-two-le.md): phase coexistence of the conditioned internal Ising system on the decorated lattice

## Expansion

Expand into: (1) characterization of quasilocality as a necessary condition for any Gibbs measure of a uniformly absolutely summable interaction (Kozlov–Sullivan theorem); (2) showing that conditioning the 2D Ising model on the alternating configuration $\eta^{\mathrm{alt}}$ on $(2\mathbb{Z})^2$ decouples the external fields on the remaining undecimated sites into a zero-field Ising model on the decorated square lattice; (3) Peierls phase coexistence of that conditioned internal system at large $\beta$, producing an essential point of discontinuity at $\eta^{\mathrm{alt}}$.

## Sources

- A. C. D. van Enter, R. Fernández, and A. D. Sokal, "Regularity properties and pathologies of position-space renormalization-group transformations: Scope and limitations of Gibbsian theory", *Journal of Statistical Physics* 72 (1993), 879–1167, Theorem 4.1, [doi:10.1007/BF01048183](https://doi.org/10.1007/BF01048183).
- R. B. Griffiths and P. A. Pearce, "Mathematical properties of position-space renormalization-group transformations", *Journal of Statistical Physics* 20 (1979), 499–545, [doi:10.1007/BF01012897](https://doi.org/10.1007/BF01012897).
