# The Rosati pairing on homomorphisms is an inner product

Let $A$ and $B$ be abelian varieties over a field $K$ of characteristic zero with polarizations
$\lambda_A$ and $\lambda_B$ over $K$. Write $H(X,Y)=\operatorname{Hom}_K(X,Y)\otimes_{\mathbb Z}\mathbb R$
for the real vector space obtained from the group of $K$-homomorphisms. For $f,h\in H(A,B)$, set

$$\langle f,h\rangle_{A,B}=\operatorname{Tr}_B(f\circ h^\dagger),$$

where $h^\dagger\in H(B,A)$ is the [Rosati adjoint](rosati-form-on-a-product/generalized-rosati-involution.md) for these
polarizations and $\operatorname{Tr}_B$ is the [trace](rosati-form-on-a-product/endomorphism-trace.md) on $H(B,B)$.
This pairing is real bilinear and symmetric, and $\langle f,f\rangle_{A,B}>0$ for every nonzero
$f\in H(A,B)$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](rosati-form-on-a-product/endomorphism-trace.md)
- [Generalized Rosati involution](rosati-form-on-a-product/generalized-rosati-involution.md)

## Proof depends on

- [Generalized Rosati involution](rosati-form-on-a-product/generalized-rosati-involution.md)
- [Trace identities for endomorphisms of an abelian variety](rosati-form-on-a-product/endomorphism-trace-identities.md)
- [Identities for the generalized Rosati involution](rosati-form-on-a-product/rosati-identities.md)
- [Endomorphisms of a product and their trace](rosati-form-on-a-product/trace-on-a-product.md)
- [The Rosati involution on a product](rosati-form-on-a-product/rosati-involution-on-a-product.md)
- [Positivity of the Rosati form on endomorphisms](rosati-positivity-on-endomorphisms.md)
- [Orthogonal decomposition of the Rosati form on a product](rosati-form-on-a-product/orthogonal-decomposition-of-the-rosati-form.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, the pairing before Proposition 2.5 and the
  conclusion after its proof, p. 2065.
