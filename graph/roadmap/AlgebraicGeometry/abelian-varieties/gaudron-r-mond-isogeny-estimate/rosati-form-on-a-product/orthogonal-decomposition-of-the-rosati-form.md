# Orthogonal decomposition of the Rosati form on a product

Let $A$ and $B$ be polarized abelian varieties over a field $K$ of characteristic zero, with both
polarizations defined over $K$. Give $P=A\times B$ the [product polarization](rosati-involution-on-a-product.md).
For $X,Y$ among $A,B,P$, put $H(X,Y)=\operatorname{Hom}_K(X,Y)\otimes_{\mathbb Z}\mathbb R$ and

$$q_{X,Y}(f)=\operatorname{Tr}_Y(f\circ f^\dagger) \qquad (f\in H(X,Y)),$$

using the [Rosati map](generalized-rosati-involution.md) from $H(X,Y)$ to $H(Y,X)$ and the
[trace](endomorphism-trace.md) on $H(Y,Y)$. Write $q_X=q_{X,X}$.

The [four blocks](trace-on-a-product.md) of $H(P,P)$ are orthogonal for the Rosati form. More
precisely, for $a\in H(A,A)$, $b\in H(B,A)$, $c\in H(A,B)$ and $d\in H(B,B)$,

$$q_P\left(\begin{pmatrix}a&b\\c&d\end{pmatrix}\right)
= q_A(a)+q_{B,A}(b)+q_{A,B}(c)+q_B(d).$$

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](endomorphism-trace.md)
- [Generalized Rosati involution](generalized-rosati-involution.md)
- [Endomorphisms of a product and their trace](trace-on-a-product.md)
- [The Rosati involution on a product](rosati-involution-on-a-product.md)

## Proof depends on

- [Trace identities for endomorphisms of an abelian variety](endomorphism-trace-identities.md)
- [Endomorphisms of a product and their trace](trace-on-a-product.md)
- [The Rosati involution on a product](rosati-involution-on-a-product.md)
- [Identities for the generalized Rosati involution](rosati-identities.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, Proposition 2.5 and its proof, p. 2065, and the
  orthogonal direct sum at the top of p. 2066.
