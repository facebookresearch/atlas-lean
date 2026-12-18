# The Riemann form of a principal polarization in period coordinates

Let $(A; L)$ be a principally polarized complex abelian variety of dimension $g \ge 1$, and let
$\Omega = X + i Y$, with $X = \operatorname{Re} \Omega$ and $Y = \operatorname{Im} \Omega$, be a
[reduced period matrix](reduced-period-matrix-of-a-principal-polarization.md) of $(A; L)$, through
which $T_A$ is identified with $\mathbb{C}^g$ and $\Gamma_A$ with $\mathbb{Z}^g + \Omega \mathbb{Z}^g$.
The [Riemann form](riemann-form-of-an-invertible-sheaf.md) $H_L$ of $L$ satisfies, for every $\gamma =
m + \Omega n \in \Gamma_A$ with $m, n \in \mathbb{Z}^g$,

$$H_L(\gamma, \gamma) = {}^t \bar\gamma\, Y^{-1} \gamma = {}^t(m + X n)\, Y^{-1} (m + X n) + {}^t n\, Y
n.$$

In particular $H_L(m, m) = {}^t m\, Y^{-1} m$ for $m \in \mathbb{Z}^g$.

Autissier (arXiv:1104.5644v1, proof of Lemme 3.2, p. 6) states these equalities without proof.

The hermitian form $(z, w) \mapsto {}^t \bar z\, Y^{-1} w$ on $\mathbb{C}^g$ is
[the Riemann form $H_\Omega$ with its arguments swapped](../../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form-eq-riemann-form.md),
where $H_\Omega(z, w) = {}^t z\, Y^{-1} \bar w$ is
[the Riemann form](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form.md)
of $\Omega$. It is [positive definite](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form-pos.md),
and its imaginary part takes
[integer values](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/im-riemann-form-lattice.md)
on $\mathbb{Z}^g + \Omega \mathbb{Z}^g$, the
[period lattice](../../../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/period-lattice.md)
of the matrices $1$ and $\Omega$, whose elements are
[the vectors $m + \Omega n$](../../../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/mem-period-lattice-iff.md)
with $m, n \in \mathbb{Z}^g$ and which is
[a full lattice](../../../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/is-zlattice-period-lattice.md).

## Depends on

- [A reduced period matrix of a principally polarized complex abelian variety](reduced-period-matrix-of-a-principal-polarization.md),
  for $\Omega$ and the identifications of $T_A$ and $\Gamma_A$
- [The Riemann form of an invertible sheaf on a complex abelian variety](riemann-form-of-an-invertible-sheaf.md),
  for $H_L$

## Proof depends on

- [The Riemann form](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form.md),
  for $H_\Omega$
- [The Appell–Humbert form is the Riemann form with its arguments swapped](../../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form-eq-riemann-form.md)
- [$H_\tau$ is positive definite](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form-pos.md)
- [$E_\tau$ on the lattice $\Lambda_\tau = \mathbb{Z}^g + \tau \mathbb{Z}^g$](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/im-riemann-form-lattice.md)
- [Period Lattice](../../../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/period-lattice.md)
- [Mem period Lattice iff](../../../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/mem-period-lattice-iff.md)
- [The period lattice is a full lattice](../../../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/is-zlattice-period-lattice.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: the norm $\lVert x \rVert_Y^2 = {}^t x Y x$, §2, p. 3; the proof
  of Lemme 3.2, p. 6 (the formula for $H_L(\gamma; \gamma)$ at $\gamma = m + \Omega n$, and $\lVert m'
  \rVert_{Y^{-1}}^2 = H(m'; m')$ for $m' \in \mathbb{Z}^g$). The published version, Math. Z. 273
  (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
