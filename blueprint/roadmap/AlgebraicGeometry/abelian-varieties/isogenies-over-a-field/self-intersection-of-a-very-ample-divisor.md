# Positivity of the self-intersection of a very ample divisor on an abelian variety

Let $A$ be an [abelian variety](../abelian-schemes/abelian-scheme.md) of dimension $g$ over a field
$k$ and $D$ a very ample divisor on $A$. Then the self-intersection number $(D^g) = (D \cdot \ldots
\cdot D)$ is positive: it is the degree of $A$ in the projective embedding $A \hookrightarrow
\mathbb{P}^N$ that the complete linear system of $D$ defines.

Milne's proof: the linear system of $D$ consists, up to its fixed components, of the hyperplane
sections of $A$, so $(D^g)$ may be computed with hyperplane sections $H_1 \cap A, \ldots, H_g \cap A$
that intersect properly; then $((H_1 \cap A) \cdot \ldots \cdot (H_g \cap A)) = \deg(A) \ne 0$, and
the $H_i$ may be chosen so that $H_1 \cap \ldots \cap H_g \cap A$ consists of exactly $\deg(A)$ points
of multiplicity one.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the degree of $A$ in a projective embedding, and the existence of hyperplanes $H_1, \ldots, H_g$
  whose sections intersect $A$ properly in $\deg(A)$ points of multiplicity one;
- the computation of an intersection number of divisors through linearly equivalent divisors that
  intersect properly (Milne refers to Chapter 12 of his notes on algebraic geometry).

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Intersection numbers and Riemann–Roch for nef line bundles](../../birational-geometry/intersection-numbers-of-nef-line-bundles.md),
  for intersection numbers

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Theorem 7.2, p. 33.
