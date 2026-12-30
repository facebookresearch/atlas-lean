# Twisting a finite locally free group scheme by an unramified quadratic character

Let $K$ be a finite extension of $\mathbb Q_\ell$ with the ring of integers $\mathcal O$, an algebraic closure $\overline K$ and the absolute Galois group $G_K$. Let $G$ be a commutative [finite locally free group scheme](../../abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md) over $\mathcal O$, written multiplicatively, and let $\psi:G_K\to\{\pm1\}$ be a character that is trivial on the inertia group.

There are a commutative finite locally free group scheme $G^\psi$ over $\mathcal O$, of the same rank as $G$, and an isomorphism of groups $\alpha:G(\overline K)\to G^\psi(\overline K)$ with

$$
\sigma(\alpha(g))=\alpha\bigl(\sigma(g)^{\psi(\sigma)}\bigr)\qquad\text{for }g\in G(\overline K),\ \sigma\in G_K .
$$

If $G$ is annihilated by an integer $m\ge1$, then so is $G^\psi$.

## Depends on

- [Finite locally free group schemes and Cartier duality](../../abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md)

## Proof depends on

- [Residue Galois group as the quotient by inertia](../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/residue-galois-group-as-the-quotient-by-inertia.md), for the residue extension of the unramified quadratic extension $K'$ of $K$ that belongs to $\psi$
- The ring of integers of a finite extension of $K$ is a free $\mathcal O$-module, of rank the degree of the extension (`IsIntegralClosure.module_free` and `IsIntegralClosure.rank` in Mathlib).
- [Lifting generators from the residue vector space](../../../RingTheory/modules/nakayama-and-finite-modules/lifting-generators.md), that is Nakayama's lemma, for a basis of the ring of integers of $K'$
- [Faithfully flat ring maps](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/faithfully-flat-ring-maps/faithfully-flat-ring-maps.md), for the comparison of two morphisms after base change to $K'$
- [Galois descent for algebras](../../../RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/bijective-tensor-product-lift-of-forall.md), for the extension of $\mathcal O$ that belongs to $\psi$
- [Spectra of commutative Hopf algebras](../../schemes-and-morphisms/group-schemes-and-hopf-algebras/affine-group-schemes-and-hopf-algebras/spec-of-commutative-hopf-algebras.md)

## Expansion

- A good expansion states separately that the ring of integers of an unramified quadratic extension is a Galois extension of $\mathcal O$ in the sense of the page on descent, and treats a general finite étale Galois extension with a group of automorphisms of $G$ in place of the inverse.
- Source check: look for a published form of the statement.

## Sources

- J. Tate, "p-divisible groups", in *Proceedings of a Conference on Local Fields* (Driebergen, 1966), Springer, 1967, 158–183, §1.2, for finite locally free commutative group schemes, as background. The statement and its proof are derived here.
