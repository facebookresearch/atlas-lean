# A homomorphism of abelian varieties is proper with closed image

Let $\alpha \colon A \to B$ be a [homomorphism](../../../homomorphisms-of-abelian-schemes.md) of
[abelian varieties](../../../abelian-schemes/abelian-scheme.md) over a field $k$. Then $\alpha$ is
proper, and its image $\alpha(A)$ is a closed subvariety of $B$.

Milne's proof: $A$ is complete, so its structure map to the point $\operatorname{Spec} k$ is proper.
It is the composite of $\alpha$ with the structure map of $B$, which is separated, so $\alpha$ is
proper. As $A$ is complete, $\alpha(A)$ is closed in $B$ (Milne cites Proposition 7.3 (c) of his notes
on algebraic geometry: the image of a complete variety under a regular map is closed and complete).

## Depends on

- [Abelian scheme](../../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../../../homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties
- [Geometrically reduced variety over a field](../../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md), for varieties over $k$

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Proposition 7.1, p. 32
  ("Because A is complete, α(A) is a closed subvariety of B (AG 7.3c)"; "if β ∘ α is proper and β is
  separated, then α is proper (Hartshorne 1977, p102). We apply this to the sequence of maps
  A → B → pt to deduce that α is proper").
- J. S. Milne, *Algebraic Geometry*, course notes, version 5.10 (2008),
  <https://www.jmilne.org/math/CourseNotes/AG510.pdf>: Chapter 7 ("Throughout this chapter, k is an
  algebraically closed field"), Proposition 7.3 (c), p. 123 ("Let V be a complete variety. … (c) For
  any morphism φ: V → W, φ(V) is closed and complete").
