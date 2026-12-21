# Injectivity diameter under an isogeny

Let $f \colon A \to B$ be an [isogeny](../../isogenies-of-abelian-schemes.md) of complex
[abelian varieties](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) and $L$ a
[polarization](../../rigidity-line-bundles-and-duality/polarization.md) of $B$. Then

$$\rho(B, L) \le \rho(A, f^* L) \le (\deg f)\, \rho(B, L),$$

where $\rho$ is the
[injectivity diameter](../autissier-matrix-lemma-proof/injectivity-diameter-of-a-polarization.md),
the least norm of a nonzero period for the norm of the Riemann form.

This is Lemme 3.4 of Gaudron and Rémond. In their proof, $f$ lifts to an isomorphism $df \colon t_A
\to t_B$ with $df(\Omega_A) \subset \Omega_B$; the cokernel of this inclusion has cardinality $\deg
f$, so $(\deg f)\, \Omega_B \subset df(\Omega_A)$ as well (the text writes this inclusion as
$\Omega_B \subset (\deg f)\, df(\Omega_A)$). The Riemann form of $f^* L$ is that of
$L$ composed with $df$, so $\lVert x \rVert_{f^* L} = \lVert df(x) \rVert_L$ and $\rho(A, f^* L) =
\min \{ \lVert x \rVert_L : x \in df(\Omega_A) \setminus \{0\} \}$; the two inclusions of lattices
give the two inequalities.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for complex
  abelian varieties
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for isogenies and their
  degree
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for $L$ and $f^* L$
- [The injectivity diameter of a polarized complex abelian variety](../autissier-matrix-lemma-proof/injectivity-diameter-of-a-polarization.md),
  for $\rho$

## Proof depends on

- [The exponential and the lattice of periods of a complex abelian variety](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md),
  for the tangent spaces and lattices of periods of $A$ and $B$
- [The Riemann form of an invertible sheaf on a complex abelian variety](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the Riemann forms of $L$ and $f^* L$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Lemme 3.4 and its proof, p. 9.
