# Degree of multiplication by n

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-scheme.md) of dimension $g$ over a field
$k$ and $n \ge 1$ an integer. Then the [isogeny](multiplication-by-n-is-finite-flat-and-surjective.md)
$n_A \colon A \to A$ has degree $n^{2g}$: the locally free $\mathcal{O}_A$-module $(n_A)_*
\mathcal{O}_A$ has rank $n^{2g}$.

Milne's proof: let $L = \mathcal{O}(D)$ be a
[symmetric very ample line bundle](symmetric-very-ample-line-bundle.md). By the projection formula
for intersection numbers,

$$(n_A^* D \cdot \ldots \cdot n_A^* D) = \deg(n_A) \, (D \cdot \ldots \cdot D),$$

and $n_A^* D \sim n^2 D$ by the [theorem of the cube](../../theorem-of-the-cube.md), so the left side is
$((n^2 D)^g) = n^{2g} (D^g)$. As $(D^g) > 0$ by the
[positivity of the self-intersection of a very ample divisor](self-intersection-of-a-very-ample-divisor.md),
$\deg(n_A) = n^{2g}$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Multiplication by n is finite, flat and surjective](multiplication-by-n-is-finite-flat-and-surjective.md),
  for the degree of $n_A$

## Proof depends on

- [A symmetric very ample line bundle on an abelian variety](symmetric-very-ample-line-bundle.md),
  for $D$
- [Theorem of the cube, theorem of the square and the seesaw principle](../../theorem-of-the-cube.md),
  for $n_A^* L \cong L^{\otimes n^2}$ for a symmetric $L$ (its item 4)
- [Intersection numbers and Riemann–Roch for nef line bundles](../../../birational-geometry/positivity-of-line-bundles/intersection-numbers-of-nef-line-bundles.md),
  for the projection formula (its item 5)
- [Positivity of the self-intersection of a very ample divisor on an abelian variety](self-intersection-of-a-very-ample-divisor.md),
  for $(D^g) > 0$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 7.2 and its proof, p. 33, and
  the definition of the degree of an isogeny, p. 32.
