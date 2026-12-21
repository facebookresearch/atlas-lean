# Étaleness of multiplication by n on an abelian variety

This node is still to be broken down: the statement is precise, but its proof is not.

Let $k$ be a field, $A$ an abelian variety over $k$ of positive dimension and $n > 0$ an integer.
Then multiplication $n_A \colon A \to A$ by $n$ is étale if and only if its differential
$(d n_A)_0 = n$ on $T_0 A$ is an isomorphism, that is, if and only if the characteristic of $k$
does not divide $n$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties, the abelian schemes over
  $\operatorname{Spec} k$
- [Tangent space at the identity of a group scheme](tangent-space-at-the-identity.md), for the
  differential
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md), for
  étaleness

## Proof depends on

- [Étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md),
  for étaleness at the identity
- [Differential of a sum of homomorphisms of abelian varieties](differential-of-a-product-of-morphisms.md), for
  $(d n_A)_0 = n$

Its other inputs are listed under Expansion.

## Expansion

- Prove that a morphism of smooth $k$-schemes is étale at a $k$-rational point exactly when its map on tangent spaces at that point is an isomorphism (stated without proof in Milne (2008), proof of Theorem I.7.2).
- Prove that if $n_A$ is étale at $0$, then $n_A$ is étale at every point of $A$ (stated without proof in Milne (2008), proof of Theorem I.7.2).

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (16 March 2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Theorem I.7.2 and its proof, p. 33
  ("$(d n_A)_0 = n$ \[…\] this is an isomorphism if $\operatorname{char}(k)$ does not divide $n$,
  and it is zero otherwise. In the first case, $n_A$ is etale at $0$, and hence (by homogeneity) at
  every point; in the second it isn't").
