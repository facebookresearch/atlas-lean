# A reduced period matrix of a principally polarized complex abelian variety

Let $A$ be a complex abelian variety of dimension $g \ge 1$ with a principal
[polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$. Let $\mathfrak{S}_g$ be the
[Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md),
and for $\Omega \in \mathfrak{S}_g$ let

$$\theta_\Omega(z) = \sum_{n \in \mathbb{Z}^g} \exp\bigl(i \pi\, {}^t n \Omega n + 2 i \pi\, {}^t n
z\bigr) \qquad (z \in \mathbb{C}^g).$$

There is $\Omega \in \mathfrak{S}_g$, reduced in the sense of Siegel, with an isomorphism
$A(\mathbb{C}) \simeq \mathbb{C}^g / (\mathbb{Z}^g + \Omega \mathbb{Z}^g)$ under which $L$ is induced
by the divisor $\Theta = \operatorname{div}(\theta_\Omega)$. Under this isomorphism the tangent space
$T_A$ at the origin is $\mathbb{C}^g$ and the lattice of periods $\Gamma_A$
([the exponential and the lattice of periods](exponential-and-lattice-of-periods.md)) is
$\mathbb{Z}^g + \Omega \mathbb{Z}^g$.

Autissier fixes such a matrix $\Omega$ and refers to J.-I. Igusa, *Theta functions*, Grundlehren der
math. Wissenschaften 194 (1972), §V.4, which was not read.

## Depends on

- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [The Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [The exponential and the lattice of periods of a complex abelian variety](exponential-and-lattice-of-periods.md),
  for $T_A$ and $\Gamma_A$
- [The Riemann theta function](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-theta.md), for $\theta_\Omega$
- [The period lattice](../../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/period-lattice.md), for the matrices $I_g$ and $\Omega$
- [Siegel's fundamental domain](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/fundamental-domain.md),
  for reduction in the sense of Siegel: [condition S. 1](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/siegel-s1.md),
  [condition S. 2](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/siegel-s2.md)
  and [condition S. 3](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/siegel-s3.md)

## Proof depends on

- [Period matrices of principally polarized complex abelian varieties](../../theta-height/period-matrices.md),
  for the initial period matrix, the orbit criterion for isomorphism and the theta divisor
- [Siegel's reduction theorem](../../theta-height/siegel-reduction-theorem.md), for a reduced representative of that orbit
- [The lattice $\mathbb{Z}^g + \Omega \mathbb{Z}^g$ is a full lattice](../../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/is-zlattice-period-lattice-one.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.2, p. 5 (the Siegel space, $\theta_\Omega$, and the choice
  of $\Omega$ reduced in the sense of Siegel with $A(\mathbb{C}) \simeq \mathbb{C}^g / (\mathbb{Z}^g +
  \Omega \mathbb{Z}^g)$ and $L$ induced by $\operatorname{div}(\theta_\Omega)$); the proof of Lemme
  3.2, p. 6 (the identification of $T_A$ with $\mathbb{C}^g$ and of $\Gamma_A$ with $\mathbb{Z}^g +
  \Omega \mathbb{Z}^g$). The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
