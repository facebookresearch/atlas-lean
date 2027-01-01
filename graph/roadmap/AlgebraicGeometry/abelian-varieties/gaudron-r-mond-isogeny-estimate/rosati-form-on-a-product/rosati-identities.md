# Identities for the generalized Rosati involution

Let $A,B,C$ be abelian varieties over a field $K$ of characteristic zero with polarizations
$\lambda_A,\lambda_B,\lambda_C$ defined over $K$. Write
$H(X,Y)=\operatorname{Hom}_K(X,Y)\otimes_{\mathbb Z}\mathbb Q$, with homomorphisms defined over
$K$, and use the [Rosati map](generalized-rosati-involution.md) for each ordered pair. For
$f\in H(A,B)$, $h\in H(B,C)$ and $u\in\operatorname{End}_K(A)$:

1. If $\lambda_A$ is principal and $f\in\operatorname{Hom}_K(A,B)$, then
   $f^\dagger\in\operatorname{Hom}_K(B,A)$.
2. $(f^\dagger)^\dagger=f$ and $(h\circ f)^\dagger=f^\dagger\circ h^\dagger$.
3. The [trace](endomorphism-trace.md) satisfies $\operatorname{Tr}_A(u^\dagger)=\operatorname{Tr}_A(u)$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Generalized Rosati involution](generalized-rosati-involution.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](endomorphism-trace.md)

## Proof depends on

- [Generalized Rosati involution](generalized-rosati-involution.md)
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md)
- [Identity and composites of isogenies](../complete-reducibility/identity-and-composites-of-isogenies.md)
- [Fibre rank of a composite of finite flat morphisms](../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/finrank-comp-of-finrank-eq-const.md)
- [The order of an isogeny kernel equals the degree](../complete-reducibility/isogeny-kernel-order-equals-degree.md)
- [Finite locally free group schemes and Cartier duality](../../deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md)
- [Polynomiality of the degree on the endomorphisms of an abelian variety](degree-polynomial-on-endomorphisms.md)
- [Trace identities for endomorphisms of an abelian variety](endomorphism-trace-identities.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, the paragraphs between Définition 2.4 and
  Proposition 2.5, pp. 2064–2065.
- J. S. Milne, *Abelian Varieties*, Chapter V of *Arithmetic Geometry* (Springer, 1986),
  revision of 2 January 2022, <https://www.jmilne.org/math/xnotes/AVs.pdf>: §17, p. 35
  (involution and reversal of composition on rational endomorphisms).
