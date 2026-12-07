# A reduced period matrix of a principally polarized complex abelian variety

Let $A$ be a complex abelian variety of dimension $g \ge 1$ with a principal
[polarization](../../polarization.md) $L$. Let $\mathfrak{S}_g$ be the
[Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-and-congruence-subgroups/upper-half-space.md)
and $\mathfrak{F}_g \subset \mathfrak{S}_g$
[Siegel's fundamental domain](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-and-congruence-subgroups/fundamental-domain.md),
and for $\Omega \in \mathfrak{S}_g$ let

$$\theta_\Omega(z) = \sum_{n \in \mathbb{Z}^g} \exp\bigl(i \pi\, {}^t n \Omega n + 2 i \pi\, {}^t n
z\bigr) \qquad (z \in \mathbb{C}^g).$$

Then there is $\Omega \in \mathfrak{F}_g$ with an isomorphism of analytic groups $A(\mathbb{C}) \simeq
\mathbb{C}^g / (\mathbb{Z}^g + \Omega \mathbb{Z}^g)$ under which $L$ is induced by the divisor $\Theta
= \operatorname{div}(\theta_\Omega)$. Under this isomorphism the tangent space $T_A$ at the origin is
$\mathbb{C}^g$ and the lattice of periods $\Gamma_A$
([the exponential and the lattice of periods](exponential-and-lattice-of-periods.md)) is
$\mathbb{Z}^g + \Omega \mathbb{Z}^g$.

Autissier fixes such a matrix $\Omega$, reduced in the sense of Siegel, and refers to J.-I. Igusa,
*Theta functions*, Grundlehren der math. Wissenschaften 194 (1972), §V.4, which was not read.

The proof starts from items 1 and 2 of
[Period matrices of principally polarized complex abelian varieties](../../theta-height/period-matrices.md):
a point $\tau \in \mathfrak{S}_g$ with $(A, L) \cong \mathbb{C}^g / (\mathbb{Z}^g + \tau
\mathbb{Z}^g)$ as principally polarized complex abelian varieties, which stays such a point when
$\tau$ is replaced by $\gamma \cdot \tau$ for $\gamma \in \operatorname{Sp}_{2g}(\mathbb{Z})$, and the
sheaves defining the polarization given there through the divisor of the Riemann theta function.
That every orbit of $\operatorname{Sp}_{2g}(\mathbb{Z})$ in $\mathfrak{S}_g$ meets $\mathfrak{F}_g$,
the matrices reduced in the sense of Siegel: No source cited here states this step.

## Depends on

- [Polarization](../../polarization.md), for principal polarizations
- [The Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-and-congruence-subgroups/upper-half-space.md)
- [Siegel's fundamental domain](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-and-congruence-subgroups/fundamental-domain.md)
- [The exponential and the lattice of periods of a complex abelian variety](exponential-and-lattice-of-periods.md),
  for $T_A$ and $\Gamma_A$

## Proof depends on

- [Period matrices of principally polarized complex abelian varieties](../../theta-height/period-matrices.md),
  for items 1 and 2 and the theta divisor

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.2, p. 5 (the Siegel space, $\theta_\Omega$, and the choice
  of $\Omega$ reduced in the sense of Siegel with $A(\mathbb{C}) \simeq \mathbb{C}^g / (\mathbb{Z}^g +
  \Omega \mathbb{Z}^g)$ and $L$ induced by $\operatorname{div}(\theta_\Omega)$); the proof of Lemme
  3.2, p. 6 (the identification of $T_A$ with $\mathbb{C}^g$ and of $\Gamma_A$ with $\mathbb{Z}^g +
  \Omega \mathbb{Z}^g$). The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
