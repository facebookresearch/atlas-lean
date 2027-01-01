# Quasi-isomorphisms between K-projective complexes

Let $f:X\to Y$ be a map of integer-graded cochain complexes in an abelian category.
Suppose both $X$ and $Y$ are [K-projective](../homotopy-category-of-complexes/homotopically-projective-complexes/the-k-projective-condition.md). Then $f$ is a
[quasi-isomorphism](../../complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md) if and only if it is a
[homotopy equivalence](../homotopy-category-of-complexes/chain-homotopy-equivalence.md): there is a cochain map $g:Y\to X$ with
$g\circ f$ homotopic to the identity of $X$ and $f\circ g$ homotopic to the identity of $Y$.

## Sources

- The mathlib Community, *mathlib4*, [`CochainComplex.IsKProjective.quasiIso_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/KProjective.lean#L51 "CochainComplex.IsKProjective.quasiIso_iff") at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
