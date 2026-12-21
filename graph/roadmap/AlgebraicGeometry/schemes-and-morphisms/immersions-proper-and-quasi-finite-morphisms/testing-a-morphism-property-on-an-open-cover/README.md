# Testing a morphism property on an open cover

Let $P$ be a property of scheme morphisms that is local for the Zariski topology on the target. Given a scheme map $f:X→Y$ and an open cover $(U_i→Y)_{i∈I}$, $f$ has $P$ if and only if every projection $X×_Y U_i→U_i$ has $P$. Here $I$ indexes the cover and the projection is the restriction of $f$ to that chart.

## Idea

For a property local on the target, one may check each restricted morphism instead of the global one. The opens cover the target, not merely the image of the source.

## Statements

- [The target open cover test](the-target-open-cover-test.md) — `AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_openCover`.

## In Mathlib

- [Diagonals and open covers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Constructors.lean#L67 "AlgebraicGeometry.HasAffineProperty.diagonal_of_openCover")
- [Recognizing isomorphisms by a homeomorphism of spaces and a bijection on every stalk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/IsIso.lean#L32 "AlgebraicGeometry.isomorphisms_eq_stalkwise")
- [Source-local closure for a chosen class of covering maps, with Zariski open covers as a special case](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/LocalClosure.lean#L29 "AlgebraicGeometry.sourceLocalClosure")
- [Building a scheme property from affine-coordinate tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/RingHomProperties.lean#L105 "AlgebraicGeometry.affineLocally")
