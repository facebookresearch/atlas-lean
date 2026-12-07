# Hyperplane sections of an abelian variety in general position

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-scheme.md) of dimension $g$ over an
algebraically closed field $k$, embedded in $\mathbb{P}^n$ by the complete linear system of a very ample
divisor, and let $\deg(A)$ be its degree in $\mathbb{P}^n$, the number of points in which $A$ meets a
general linear subspace of codimension $g$. Then there are hyperplanes $H_1, \ldots, H_g$ of
$\mathbb{P}^n$ such that the hyperplane sections $H_1 \cap A, \ldots, H_g \cap A$
[intersect properly](intersection-numbers-under-linear-equivalence.md), and then

$$((H_1 \cap A) \cdot \ldots \cdot (H_g \cap A)) = \deg(A) \ne 0.$$

The $H_i$ may even be chosen so that every point of $H_1 \cap \ldots \cap H_g \cap A$ has multiplicity
one, so that this set has exactly $\deg(A)$ points.

Milne does not define $\deg(A)$ in the passage cited here; this page reads it as the degree of $A$ as a
closed subvariety of $\mathbb{P}^n$ above, and states the result over an algebraically closed field,
where the count of points is meant. No source cited here states this step.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Intersection numbers of divisors are invariant under linear equivalence](intersection-numbers-under-linear-equivalence.md),
  for divisors that intersect properly and their intersection number

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, Version 2.0, March 16, 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Theorem 7.2, p. 33 ("We can
  find hyperplanes H₁, ..., H_g in ℙⁿ such that H₁ ∩ A, ..., H_g ∩ A will intersect properly, and then
  ((H₁ ∩ A) · … · (H_g ∩ A)) = deg(A) ≠ 0. (In fact one can even choose the Hᵢ so that the points of
  intersection are of multiplicity one, so that (⋂ Hᵢ) ∩ A has exactly deg(A) points.)").
