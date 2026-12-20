# Avoidance and essential minima

Let $A$ be a complex
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) with a
[polarization](../../rigidity-line-bundles-and-duality/polarization.md) $L$. Let $t_A$ be its tangent space at the origin,
$\Omega_A \subset t_A$ its lattice of periods, $\lVert \cdot \rVert_L$ the hermitian norm $\lVert
z \rVert_L^2 = H(z, z)$ given by the positive definite
[Riemann form](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md) $H$ of
$L$, and $d_L$ the associated distance. For an
[abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) $B$ of $A$, with tangent space
$t_B \subset t_A$ and lattice of periods $\Omega_B$, the **avoidance minimum** of $B$ relative to
$(A, L)$ is the real number

$$\delta(A, L, B) = \min \{ d_L(\omega, t_B) : \omega \in \Omega_A \setminus \Omega_B \},$$

and the **essential minimum** of $(A, L)$ is

$$\delta(A, L) = \sup_B \delta(A, L, B),$$

the supremum over all abelian subvarieties $B \ne A$.

For $B = \{0\}$ the avoidance minimum is the injectivity diameter $\rho(A, L) = \min \{ \lVert
\omega \rVert_L : \omega \in \Omega_A \setminus \{0\} \}$, so $\rho(A, L) \le \delta(A, L)$. For
other $B$ the inequality $\rho(A, L) \le \delta(A, L, B)$ fails in general: for an elliptic curve
$E$ with a polarization $L_0$, the product polarization $L_0 \boxtimes L_0$ on $E \times E$ and
the diagonal $B$, $\delta(A, L, B) = \rho(A, L) / \sqrt{2}$. Gaudron and Rémond read
$\delta(A, L, B)$ as the least norm of a nonzero element of the lattice $\Omega_A / \Omega_B$ of
the real vector space $t_A / t_B$, with the quotient norm.

Gaudron and Rémond take the Riemann form $H$ of $L$ from its
[Appell–Humbert datum](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md), and it is
[positive definite](../autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md) because $L$ is ample.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for complex
  abelian varieties
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [The exponential and the lattice of periods of a complex abelian variety](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md),
  for $t_A$ and $\Omega_A$
- [The Riemann form of an invertible sheaf on a complex abelian variety](../autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the Riemann form
- [The Riemann form is positive definite exactly for ample sheaves](../autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md),
  for the norm $\lVert \cdot \rVert_L$
- [The injectivity diameter of a polarized complex abelian variety](../autissier-matrix-lemma-proof/injectivity-diameter-of-a-polarization.md),
  for $\rho(A, L)$
- [Quotient of an abelian variety by an abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  §2.4, the Riemann form, the norm $\lVert \cdot \rVert_L$ and $\rho(A, L)$, p. 7; §4.1,
  Définition 4.1 and the example $E \times E$, p. 12; the quotient lattice $\Omega_A / \Omega_B$,
  proof of Proposition 4.4, p. 12.
