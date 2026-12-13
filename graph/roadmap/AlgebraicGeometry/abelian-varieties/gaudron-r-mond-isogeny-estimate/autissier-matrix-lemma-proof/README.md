# Autissier's matrix lemma and its proof

The pages follow P. Autissier, *Un lemme matriciel effectif*, which bounds the stable Faltings
height of a principally polarized abelian variety over a number field from below by its
injectivity diameters, the first minima of its lattices of periods for the hermitian norms of its
Riemann forms. Section 2 of the article is geometry of numbers for a positive definite matrix
$Y$: the first and inhomogeneous minima of $\mathbb{Z}^g$ for the norm of $Y$, and the periodized
Gaussian $f_Y$, whose mean logarithm over $[0, 1]^g$ is bounded by these minima. Section 3
combines a lower bound of Bost for the height, in terms of an integral invariant $I(A; L)$ of each
complex fibre, with a bound for $I(A; L)$ computed on a reduced period matrix through Jensen's
inequality and Parseval's formula.

- [Autissier's matrix lemma](matrix-lemma.md)
- [Autissier's lower bound for the height by the injectivity diameters](height-lower-bound-by-injectivity-diameters.md)
- [Bost's lower bound for the height by Autissier's invariant](bost-lower-bound-by-the-invariant-i.md)
- [Lower bound for Autissier's invariant](lower-bound-for-the-invariant-i.md)
- [Distance to the integer lattice for a positive definite matrix](distance-to-the-integer-lattice.md)
- [Inhomogeneous minimum and the first minimum of the inverse matrix](inhomogeneous-minimum-and-first-minimum-of-the-inverse.md)
- [Mean square distance to the integer lattice](mean-square-distance-to-the-integer-lattice.md)
- [Monotonicity and mean logarithm of the periodized Gaussian](periodized-gaussian-monotonicity-and-mean-logarithm.md)
- [Bound for the mean logarithm of the periodized Gaussian](mean-logarithm-of-the-periodized-gaussian.md)
- [First minimum of the imaginary part on Siegel's fundamental domain](first-minimum-on-siegel-s-fundamental-domain.md)
- [The injectivity diameter of a reduced period matrix](min-i-inf-sqrt-quad-form-eq-min-sqrt-suc.md)
- [Jensen's inequality and Parseval's formula for the norm of the theta function](jensen-and-parseval-for-the-theta-norm.md)
- [The real inequality behind the simplified matrix lemma](real-inequality-for-the-matrix-lemma.md)
- [The cubist metric of a line bundle on a complex abelian variety](cubist-metric-on-a-line-bundle-over-a-complex-abelian-variety.md)
- [The metric of the cube on the theta divisor](theta-metric-is-a-metric-of-the-cube.md)
- [Autissier's invariant of a principally polarized complex abelian variety](invariant-i-of-a-principal-polarization.md)
- [Bost's bound by integrals of theta functions](bost-bound-by-theta-integrals.md)
- [The Néron–Tate height and the normalized theta function at a point](neron-tate-height-and-normalized-theta-at-a-point.md)
- [Number of torsion points on a symmetric theta divisor](torsion-points-on-a-symmetric-theta-divisor.md)
- [The exponential and the lattice of periods of a complex abelian variety](exponential-and-lattice-of-periods.md)
- [The Riemann form of an invertible sheaf on a complex abelian variety](riemann-form-of-an-invertible-sheaf.md)
- [The Riemann form is positive definite exactly for ample sheaves](riemann-form-positive-definite-iff-ample.md)
- [The injectivity diameter of a polarized complex abelian variety](injectivity-diameter-of-a-polarization.md)
- [A reduced period matrix of a principally polarized complex abelian variety](reduced-period-matrix-of-a-principal-polarization.md)
- [The Riemann form of a principal polarization in period coordinates](riemann-form-in-period-coordinates.md)

Several steps use statements about the Siegel upper half space, Siegel's fundamental domain, the
norm of the theta function and the first successive minimum of a positive definite matrix that the
Lean library proves but that have no pages yet; each proof names them in its prose, and those steps
get dependency links once the pages of these declarations are written.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, Math. Z. 273 (2013), 355–361,
  [Un lemme matriciel effectif](https://doi.org/10.1007/s00209-012-1008-x) (the published version was not read); read in the
  version arXiv:1104.5644 (version 1), <https://arxiv.org/abs/1104.5644v1>, pp. 1–6.
- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322> (the published version was not
  read); read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Théorème 3.1, Proposition 3.2 and its proof, p. 9, Proposition 3.6 and its proof, p. 10, and the
  appendix, §8, pp. 34–37.
