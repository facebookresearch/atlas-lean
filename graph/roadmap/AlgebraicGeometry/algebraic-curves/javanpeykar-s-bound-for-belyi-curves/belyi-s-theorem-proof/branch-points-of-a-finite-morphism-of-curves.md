# Finitely many branch points in characteristic zero

Let $k$ be a field of characteristic $0$, and let $f \colon X \to Y$ be a finite morphism of
curves over $k$, that is, of $k$-schemes that are proper, smooth of relative dimension $1$ and
geometrically irreducible. Then there is a finite set $B$ of closed points of
$Y$ such that $f$ is unramified over $Y \setminus B$, that is, the restriction $f^{-1}(Y \setminus
B) \to Y \setminus B$ is unramified.

## Depends on

- [Curve over a field](curve-over-a-field.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-extension.md)
- [Smooth morphisms of schemes](../../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- Finite morphisms of curves:
  [A finite morphism of curves has constant degree](degree-of-a-finite-morphism-of-curves.md)
- Branch points:
  [Branch points of a polynomial map of the projective line](branch-points-of-a-polynomial-map.md)

## Proof depends on

- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Separability of irreducibles in characteristic zero](../../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/irreducibles-in-characteristic-zero.md)
- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Separability of algebraic extensions of a perfect field](../../../../FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/algebraic-extensions-of-perfect-fields.md)
- [Generic unramifiedness, étaleness, and separability](generic-unramifiedness-etaleness-and-separability.md)
- Nonconstancy and dominance of the finite morphism in the statement, and
  finiteness of its induced function-field extension: required source steps.
- Finiteness of a proper closed subset of an irreducible one-dimensional
  Noetherian scheme: a required source step.
- Stacks, Tag 01WN, for the
  equivalence between being finite and being affine and proper, together
  with the required closedness property of proper morphisms.
- Preservation of unramifiedness under the restrictions used in the statement:
  a required source step.

## Expansion

Proof inputs without a page:

- State and prove that the finite morphism $f$ in the statement is nonconstant
  and dominant and that it induces a finite extension $k(X)/k(Y)$
  (see [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)).
- Complete the proof dependencies of the
  [generic unramifiedness and étaleness equivalence](generic-unramifiedness-etaleness-and-separability.md),
  including the citation-only generic-point step in Stacks, Tag 0C1C.
- State and prove that a proper closed subset of an irreducible
  one-dimensional Noetherian scheme is a finite set of closed points.
  Apply this result to $X \setminus U$ for a nonempty open $U$ on which $f$
  is unramified, including the case $X \setminus U = \varnothing$.
- Provide the proof of Stacks, Tag 01WN, and the closedness property of proper
  morphisms. Account for the closedness of the images of the points of
  $X \setminus U$ under $f$.
- Establish the restriction step for the finite set $B = f(X \setminus U)$:
  $f^{-1}(Y \setminus B) \subset U$ and the resulting unramified morphism
  $f^{-1}(Y \setminus B) \to Y \setminus B$, including $B = \varnothing$.
- Provide definitions for the scheme concepts in the statement: finite and
  proper morphisms, relative dimension, geometric
  irreducibility, closed points, and unramified morphisms, together with the
  concepts used by the missing proof inputs.

## Sources

- The Stacks project, Lemma 53.12.1 (Tag 0C1C), <https://stacks.math.columbia.edu/tag/0C1C>.
- R. Vakil, *The Rising Sea: Foundations of Algebraic Geometry*, draft of October 21, 2025, <https://math.stanford.edu/~vakil/216blog/FOAGoct2125public.pdf>, §21.4, pp. 617–618: for a generically separable morphism of smooth varieties of
  the same dimension, "We call the locus of non-smoothness (in $X$) the ramification locus, and its
  image (in $Y$) the branch locus", and "Suppose now that $X$ and $Y$ are dimension 1. Then the
  ramification locus is a finite set (ramification points) of $X$, and the branch locus is a finite
  set (branch points) of $Y$"; Definition 21.4.1: "finite morphisms of integral schemes are
  automatically separable in characteristic 0".
- B. Köck, *Belyi's theorem revisited*, Beitr. Algebra Geom. 45 (2004), no. 1, 253–265, <https://www.emis.de/ft/11086>, proof of Theorem 3.3, p. 262, where the critical values of the chosen morphism
  form the finite set to which Lemma 3.5 is applied.
