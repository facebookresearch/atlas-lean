# Autissier's invariant of a principally polarized complex abelian variety

Let $(A; L)$ be a principally polarized complex abelian variety of dimension $g \ge 1$, and $\nu_1$
the Haar measure of mass $1$ on $A(\mathbb{C})$. Choose an ample invertible sheaf $\mathcal{L}$
on $A$ defining the [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$, so that $h^0(A; \mathcal{L}) = 1$, a
metric of the cube $\lVert \cdot \rVert$ on $\mathcal{L}$ (a metric whose curvature is invariant
under translations), and a section $s \in \Gamma(A; \mathcal{L}) \setminus \{0\}$. Put

$$I(A; L) = -\int_{A(\mathbb{C})} \log \lVert s \rVert \, d\nu_1 + \frac{1}{2} \log
\int_{A(\mathbb{C})} \lVert s \rVert^2 \, d\nu_1.$$

This real number does not depend on the choice of $(\mathcal{L}; \lVert \cdot \rVert; s)$
(Autissier, p. 4, "on vérifie facilement").

## Expansion

This node is still to be broken down. A good expansion states and links:

- metrics of the cube on an invertible sheaf on a complex abelian variety: their existence and
  their uniqueness up to a positive constant (Autissier, p. 5, refers to L. Moret-Bailly, *Sur
  l'équation fonctionnelle de la fonction thêta de Riemann*, Compositio Math. 75 (1990), 203–217,
  §3, for the metric of the theta section);
- the invertible sheaves defining a principal polarization, which differ by translation, and their
  one-dimensional space of sections;
- the finiteness of the integral of $\log \lVert s \rVert$, whose integrand has logarithmic
  singularities along the divisor of $s$;
- the independence of $I(A; L)$ from the choices: a constant multiple of the metric or of $s$
  leaves it unchanged, and translation invariance of $\nu_1$ handles a translated sheaf.

## Depends on

- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for complex
  abelian varieties
- [The exponential and the lattice of periods of a complex abelian variety](exponential-and-lattice-of-periods.md),
  for $A(\mathbb{C})$ as a complex torus

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.1, the definition of $I(A; L)$, p. 4. The published
  version, Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not
  read.
