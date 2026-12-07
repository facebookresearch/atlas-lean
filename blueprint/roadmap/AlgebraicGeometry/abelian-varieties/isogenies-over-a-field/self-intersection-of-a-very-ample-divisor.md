# Positivity of the self-intersection of a very ample divisor on an abelian variety

Let $A$ be an [abelian variety](../abelian-schemes/abelian-scheme.md) of dimension $g$ over a field
$k$ and $D$ a very ample divisor on $A$. Then the self-intersection number $(D^g) = (D \cdot \ldots
\cdot D)$ is positive: it is the degree of $A$ in the projective embedding $A \hookrightarrow
\mathbb{P}^N$ that the complete linear system of $D$ defines.

Milne's proof, from the [steps](self-intersection-of-a-very-ample-divisor-proof/README.md): the complete
linear system of $D$ consists of the
[hyperplane sections](self-intersection-of-a-very-ample-divisor-proof/linear-system-of-a-very-ample-divisor.md)
of $A$ in the embedding $A \hookrightarrow \mathbb{P}^N$ that it defines; intersection numbers of
divisors are
[invariant under linear equivalence](self-intersection-of-a-very-ample-divisor-proof/intersection-numbers-under-linear-equivalence.md),
so $(D^g)$ may be computed with hyperplane sections $H_1 \cap A, \ldots, H_g \cap A$ that intersect
properly; and for
[hyperplanes in general position](self-intersection-of-a-very-ample-divisor-proof/hyperplane-sections-in-general-position.md),
$((H_1 \cap A) \cdot \ldots \cdot (H_g \cap A)) = \deg(A)$, the number of points of
$H_1 \cap \ldots \cap H_g \cap A$, which is positive. Two steps are still to be broken down (see below).

## Expansion

This node is still to be broken down at two steps. A good expansion states and links:

- the agreement of the intersection numbers of divisors of the steps, defined over a perfect field
  through divisors that intersect properly, with the intersection numbers of line bundles of
  [Intersection numbers and Riemann–Roch for nef line bundles](../../birational-geometry/intersection-numbers-of-nef-line-bundles.md):
  $(D_1 \cdot \ldots \cdot D_g) = (\mathcal{O}(D_1) \cdots \mathcal{O}(D_g))$. No source cited here
  states this step.
- the reduction from an arbitrary field $k$ to an algebraic closure $\bar{k}$: $A_{\bar{k}}$ is an
  abelian variety, $D_{\bar{k}}$ is very ample, and the self-intersection number does not change under
  this extension of scalars. No source cited here states this step.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Intersection numbers and Riemann–Roch for nef line bundles](../../birational-geometry/intersection-numbers-of-nef-line-bundles.md),
  for intersection numbers

## Proof depends on

- [The linear system of a very ample divisor on an abelian variety consists of its hyperplane sections](self-intersection-of-a-very-ample-divisor-proof/linear-system-of-a-very-ample-divisor.md),
  for replacing $D$ with hyperplane sections
- [Intersection numbers of divisors are invariant under linear equivalence](self-intersection-of-a-very-ample-divisor-proof/intersection-numbers-under-linear-equivalence.md),
  for the invariance of $(D^g)$
- [Hyperplane sections of an abelian variety in general position](self-intersection-of-a-very-ample-divisor-proof/hyperplane-sections-in-general-position.md),
  for $((H_1 \cap A) \cdot \ldots \cdot (H_g \cap A)) = \deg(A) > 0$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, Version 2.0, March 16, 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Theorem 7.2, p. 33.
- J. S. Milne, *Algebraic Geometry*, course notes, Version 5.10, March 19, 2008,
  <https://www.jmilne.org/math/CourseNotes/AG510.pdf>: Chapter 12, pp. 181–184.
