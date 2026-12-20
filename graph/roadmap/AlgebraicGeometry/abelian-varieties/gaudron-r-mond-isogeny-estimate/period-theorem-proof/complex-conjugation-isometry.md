# Complex conjugation is an antilinear isometry of the tangent spaces

Let $A$ be a complex
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), $\tau$ the
complex conjugation, and $\bar A$ the complex abelian variety obtained by
[base change](../../stable-faltings-height/field-base-change.md) along $\operatorname{Spec} \tau
\colon \operatorname{Spec} \mathbb{C} \to \operatorname{Spec} \mathbb{C}$, with its projection $f
\colon \bar A \to A$, an isomorphism of $\mathbb{R}$-schemes that is not a morphism of
$\mathbb{C}$-schemes. Then $f$ lifts to an antilinear isomorphism $df \colon t_{\bar A} \to t_A$ of
the tangent spaces at the origin with $df(\Omega_{\bar A}) = \Omega_A$ for the lattices of periods.
Moreover, for a [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$ of $A$, $df$ is an isometry when
$t_{\bar A}$ and $t_A$ carry the norms of the
[Riemann forms](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md) of
$f^* L$ and $L$.

In particular $\rho(\bar A, f^* L) = \rho(A, L)$. For a polarized abelian variety $(A, L)$ over a
number field $k$, an embedding $\sigma \colon k \hookrightarrow \mathbb{C}$ and $\bar\sigma = \tau
\circ \sigma$, one has $A_{\bar\sigma} = \overline{A_\sigma}$ and $L_{\bar\sigma} = f^* L_\sigma$, so
the minima attached to $(A_\sigma, L_\sigma)$ and $(A_{\bar\sigma}, L_{\bar\sigma})$ coincide, and
abelian subvarieties of $A_\sigma$ and of $A_{\bar\sigma}$ correspond through $f$.

Gaudron and Rémond's proof (p. 8) takes $L$ very ample, with Appell–Humbert datum $(H, \chi)$, and
a basis $\vartheta_0, \dots, \vartheta_m$ of its theta functions. On the complex conjugate vector
space $V$ of $t_A$, where $z \bullet v = \bar z v$, with the lattice $U = \Omega_A$, the conjugate
functions $\overline{\vartheta_j}$ are holomorphic and $(\overline{H}, \overline{\chi})$ is an
Appell–Humbert datum, so $V / U$ is an abelian variety and the $\overline{\vartheta_j}$ form a basis
of the theta functions of that datum, which embed $V / U$ in $\mathbb{P}^m_{\mathbb{C}}$; comparing
with the embedding of $A$ by the $\vartheta_j$ identifies $V / U$ with $\bar A$, the identity $V \to
t_A$ with $df$, and $f^* L$ with the pullback of $\mathcal{O}(1)$, whose Riemann form is therefore
$\overline{H}$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for complex
  abelian varieties
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Base change of an abelian variety along a field extension](../../stable-faltings-height/field-base-change.md),
  for $\bar A$ and $A_\sigma$
- [The exponential and the lattice of periods of a complex abelian variety](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md),
  for tangent spaces and lattices of periods
- [The Riemann form of an invertible sheaf on a complex abelian variety](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for Riemann forms
- [The Riemann form is positive definite exactly for ample sheaves](../autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md),
  for the norms of the Riemann forms

## Proof depends on

- [The Riemann form of an invertible sheaf on a complex abelian variety](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the Riemann form of a polarization
- [Abelian varieties are projective](../../rigidity-line-bundles-and-duality/abelian-varieties-are-projective.md), for a very ample
  representative of the polarization

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  §2.4, the Appell–Humbert data, p. 7 (after Mumford, *Abelian varieties*, p. 20, and
  Birkenhake–Lange, p. 32); §2.5, theta functions, p. 7; §2.6, Proposition 2.2 with its proof and
  the consequences for $\sigma$ and $\bar\sigma$, p. 8.
