# The injectivity diameter of a polarized complex abelian variety

Let $A$ be a complex abelian variety of dimension $g \ge 1$, with tangent space $T_A$ at the origin,
lattice of periods $\Gamma_A$ and exponential $\exp_A \colon T_A \to A(\mathbb{C})$
([the exponential and the lattice of periods](exponential-and-lattice-of-periods.md)), and let $L$
be a [polarization](../../rigidity-line-bundles-and-duality/polarization.md) of $A$, with
[Riemann form](riemann-form-of-an-invertible-sheaf.md) $H_L$, which is
[positive definite](riemann-form-positive-definite-iff-ample.md). Then $\lVert z \rVert_L =
\sqrt{H_L(z, z)}$ is a hermitian norm on $T_A$, and the **injectivity diameter** of $(A; L)$ is the
real number

$$\rho(A; L) = \min_{\gamma \in \Gamma_A \setminus \{0\}} \lVert \gamma \rVert_L =
\min_{\gamma \in \Gamma_A \setminus \{0\}} \sqrt{H_L(\gamma, \gamma)},$$

the first minimum of the lattice of periods for this norm. It is the diameter of the largest ball
on which $\exp_A$ is injective.

## Depends on

- [The exponential and the lattice of periods of a complex abelian variety](exponential-and-lattice-of-periods.md),
  for $T_A$, $\Gamma_A$ and $\exp_A$
- [The Riemann form of an invertible sheaf on a complex abelian variety](riemann-form-of-an-invertible-sheaf.md),
  for $H_L$
- [The Riemann form is positive definite exactly for ample sheaves](riemann-form-positive-definite-iff-ample.md),
  for the norm $\lVert \cdot \rVert_L$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: the injectivity diameter as the first minimum of the
  lattice of periods, p. 1; §3.1, Définition, p. 4. The published version, Math. Z. 273 (2013),
  355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, read in the
  version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>: §2.4, p. 7 (the norm
  $\lVert \cdot \rVert_L$, $\rho(A, L)$ and the ball on which $\exp_A$ is injective). The published
  version, Comment. Math. Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>, was not
  read.
