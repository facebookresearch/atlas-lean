# Étaleness of multiplication by n on an abelian variety

This node is still to be broken down: the statement is precise, but its proof is not.

Let $k$ be a field, $A$ an abelian variety over $k$ of positive dimension and $n > 0$ an integer.
Then multiplication $n_A \colon A \to A$ by $n$ is étale if and only if its differential
$(d n_A)_0 = n$ on $T_0 A$ is an isomorphism, that is, if and only if the characteristic of $k$
does not divide $n$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties, the abelian schemes over
  $\operatorname{Spec} k$
- [Tangent space at the identity of a group scheme](tangent-space-at-the-identity.md), for the
  differential
- [Étale morphisms of schemes](../../../schemes-and-morphisms/flat-smooth-and-etale-morphisms/etale-morphism-of-schemes.md), for
  étaleness

## Proof depends on

- [Étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md),
  for étaleness at the identity
- [Differential of a sum of homomorphisms of abelian varieties](differential-of-a-product-of-morphisms.md), for
  $(d n_A)_0 = n$

Its other inputs are listed under Expansion.

## Expansion

A good expansion has pages for: the criterion that a morphism of smooth $k$-schemes is étale at a
$k$-rational point exactly when its map on tangent spaces there is an isomorphism, through the
cotangent spaces of the local rings (the Stacks project, version of 14 July 2026, commit
[`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac),
Varieties, Lemma 33.16.8, Tag 0B2G, states the analogue for unramifiedness: such a morphism is
unramified at the point exactly when that map is injective) and
[étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md);
and the passage from the identity to every point by translations, after base change to an algebraic
closure ("by homogeneity" in Milne's proof).

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (16 March 2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Theorem I.7.2 and its proof, p. 33
  ("$(d n_A)_0 = n$ \[…\] this is an isomorphism if $\operatorname{char}(k)$ does not divide $n$,
  and it is zero otherwise. In the first case, $n_A$ is etale at $0$, and hence (by homogeneity) at
  every point; in the second it isn't").
