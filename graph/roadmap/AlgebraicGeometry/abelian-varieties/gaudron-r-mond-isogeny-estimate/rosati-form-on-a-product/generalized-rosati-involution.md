# Generalized Rosati involution

Let $A$ and $B$ be abelian varieties over a field $K$ of characteristic zero. Fix polarizations
$\lambda_A\colon A\to\widehat A$ and $\lambda_B\colon B\to\widehat B$ over $K$, where the hats
denote dual abelian varieties. The polarizations need only come from ample line bundles over an
algebraic closure. For $F=\mathbb Q$ or $\mathbb R$, write
$H_F(A,B)=\operatorname{Hom}_K(A,B)\otimes_{\mathbb Z} F$ for the group of $K$-homomorphisms with
scalars extended to $F$.

The generalized Rosati involution is the $\mathbb Q$-linear map

$$H_{\mathbb Q}(A,B) \longrightarrow H_{\mathbb Q}(B,A), \qquad
f \longmapsto f^\dagger = \lambda_A^{-1} \circ \widehat f \circ \lambda_B.$$

Here $\widehat f$ is the linear extension of duality on homomorphisms, and the inverse of the
isogeny $\lambda_A$ is taken in $H_{\mathbb Q}(\widehat A,A)$. For the same polarized variety in
both positions this is the Rosati involution on its rational endomorphism algebra. The same
notation denotes the real-linear extension from $H_{\mathbb R}(A,B)$ to $H_{\mathbb R}(B,A)$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Base change of an abelian variety along a field extension](../../stable-faltings-height/field-base-change.md)
- [Isogeny of abelian schemes](../is-isogeny.md)

## Proof depends on

- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Multiplication by n factors through an isogeny whose kernel it kills](../complete-reducibility/multiplication-by-n-factors-through-an-isogeny.md)
- [An isogeny is the quotient by its kernel](../complete-reducibility/isogeny-is-the-quotient-by-its-kernel.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, the field of definition and Définition 2.4,
  p. 2064, and the real extension before Proposition 2.5, p. 2065.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.0, 16 March 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §11, p. 53 (polarizations), and
  §14, p. 61 (the inverse and the Rosati involution on endomorphisms).
