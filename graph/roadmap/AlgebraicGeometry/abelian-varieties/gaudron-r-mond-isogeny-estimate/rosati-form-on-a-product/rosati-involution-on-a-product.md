# The Rosati involution on a product

Let $A$ and $B$ be abelian varieties over a field $K$ of characteristic zero with polarizations
$\lambda_A$ and $\lambda_B$ defined over $K$. Give $A\times B$ the product polarization: over an
algebraic closure where $\lambda_A=\phi_L$ and $\lambda_B=\phi_M$ for ample line bundles $L$ and
$M$, it is defined by $p_A^*L\otimes p_B^*M$, with $p_A,p_B$ the two projections.

Write $H(X,Y)=\operatorname{Hom}_K(X,Y)\otimes_{\mathbb Z}\mathbb Q$ for rational combinations of
$K$-homomorphisms. In the [block decomposition](trace-on-a-product.md), the Rosati involution on
$H(A\times B,A\times B)$ acts by

$$\begin{pmatrix} a & b \\ c & d \end{pmatrix}^{\dagger}
= \begin{pmatrix} a^\dagger & c^\dagger \\ b^\dagger & d^\dagger \end{pmatrix}.$$

Here $a\in H(A,A)$, $b\in H(B,A)$, $c\in H(A,B)$ and $d\in H(B,B)$, and each entry on the right
uses the [generalized Rosati involution](generalized-rosati-involution.md) for its own source and
target polarizations.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Base change of an abelian variety along a field extension](../../stable-faltings-height/field-base-change.md)
- [Endomorphisms of a product and their trace](trace-on-a-product.md)
- [Generalized Rosati involution](generalized-rosati-involution.md)

## Proof depends on

- [Endomorphisms of a product and their trace](trace-on-a-product.md)
- [Generalized Rosati involution](generalized-rosati-involution.md)
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, the product polarization and block identity
  following Définition 2.4, pp. 2064–2065.
