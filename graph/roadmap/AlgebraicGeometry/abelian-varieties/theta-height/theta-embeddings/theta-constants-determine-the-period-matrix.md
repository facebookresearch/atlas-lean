# Theta constants of level r determine the period matrix up to the symplectic group

Let $g \ge 1$ be an integer and $r \ge 2$ an even integer. For $\tau$ in the
[Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
$\mathfrak{S}_g$, consider the $r^{2g}$ values at $z = 0$

$$\theta_{(m_1, m_2)}(\tau, 0), \qquad m_1, m_2 \in \Bigl\{0, \frac{1}{r}, \dots, \frac{r - 1}{r}\Bigr\}^g,$$

of the
[theta functions with characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md).
They do not all vanish, so they are the homogeneous coordinates, in a fixed order of the pairs $(m_1,
m_2)$, of a point $N_r(\tau)$ of $\mathbb{P}^{r^{2g} - 1}(\mathbb{C})$. If $\tau, \tau' \in \mathfrak{S}_g$
satisfy

$$N_r(\tau) = N_r(\tau'),$$

then there is $\gamma \in \operatorname{Sp}_{2g}(\mathbb{Z})$ with $\tau' = \gamma \cdot \tau$, for the
action described with the [period matrices](../period-matrices.md). Equivalently, the principally
polarized complex abelian varieties $\mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$ and
$\mathbb{C}^g / (\mathbb{Z}^g + \tau' \mathbb{Z}^g)$ are isomorphic.

The converse is not claimed: $\gamma \cdot \tau$ and $\tau$ can have different points $N_r$.

## Depends on

- [The theta function with characteristic](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
- [The Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [Period matrices of principally polarized complex abelian varieties](../period-matrices.md), for the
  action of $\operatorname{Sp}_{2g}(\mathbb{Z})$ and the polarization of $\mathbb{C}^g / (\mathbb{Z}^g +
  \tau \mathbb{Z}^g)$

## Proof depends on

- [Quasi-periodicity of the Riemann theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-add-int-cast-and-add-mul-v.md)
- [The Riemann theta function is holomorphic in $z$](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/differentiable-riemann-theta.md)
- [The Riemann form of an invertible sheaf on a complex abelian variety](../../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the line bundle whose sections are the multiples of the Riemann theta function
- [The Riemann form is positive definite exactly for ample sheaves](../../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md),
  for the ampleness of this line bundle
- [$H_\tau$ is positive definite](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form-pos.md)
- [The Appell–Humbert form is the Riemann form with its arguments swapped](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/appell-humbert-form-eq-riemann-form.md)
- [GAGA](../../../hodge-theory/complex-analytic-spaces-and-gaga/general-analytic-geometry/gaga.md), by which this
  line bundle is algebraic and its analytic sections, and those of its powers, are the algebraic ones
- [Abelian varieties embedded by a fourth or higher power are intersections of quadrics](../../rigidity-line-bundles-and-duality/abelian-varieties-are-intersections-of-quadrics.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md), for
  morphisms that preserve the origin
- [Period matrices of principally polarized complex abelian varieties](../period-matrices.md), for the
  isomorphism classes as orbits of $\operatorname{Sp}_{2g}(\mathbb{Z})$

## Expansion

First compare the statement with the two works below, which study theta constants through the equations
of the abelian variety. A good expansion has pages for:

- the theta functions of order $m$ for the lattice $\mathbb{Z}^g + \tau \mathbb{Z}^g$, a space of
  dimension $m^g$, with the basis given by Fourier series, the basis given by the functions $z \mapsto
  \theta_{(m_1, m_2)}(\tau, rz)$ for $m = r^2$, and a member that does not vanish at the origin for $m \ge
  2$;
- the lemma that, for $n = r^2$, a theta function of order $2n$ that vanishes at the $n^{2g}$ points of
  order dividing $n$ is zero, so that $N_r(\tau)$ determines the quadrics that contain the image of the
  embedding by the theta functions of order $n$.

## Related topics

- [Theta Nullwerte of the theta embedding](theta-nullwerte.md), which identifies $N_r(\tau)$ with the image
  of the origin under a theta embedding of level $r$

## Sources

- The statement in this form and its proof are derived here.
- D. Mumford, "On the equations defining abelian varieties. I", Inventiones Mathematicae 1 (1966),
  287–354, <https://doi.org/10.1007/BF01389737>, for theta constants as coordinates of abelian varieties
  with a theta structure.
- J.-I. Igusa, *Theta Functions*, Grundlehren 194, Springer, 1972, Chapters IV and V, for the equations of
  abelian varieties and for theta constants.
