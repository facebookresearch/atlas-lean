# Reflexive real and complex Banach spaces

Let E be Banach over K=R or C. Its norm dual E* consists of bounded K-linear functionals with operator norm, and E** is the norm dual of E*. The canonical map J_E:E→E** is J_E(x)(f)=f(x). E is reflexive when J_E is onto. Over these scalar fields J_E is a linear isometry, so onto makes it an isometric isomorphism.

## Construction

Use the shared canonical bidual map and its norm-isometry page, backed by the exact native inclusionInDoubleDual and inclusionInDoubleDualLi constructions. The new definition is the surjectivity predicate over the chosen scalar field; it is not a second canonical J construction.

## Depends on

- [Real and complex Banach-space conventions](../../../normed-spaces/real-or-complex-banach-space.md)
- [The canonical bidual map](../../james-compactness-support/duality/canonical-bidual-map.md)

## Proof depends on

- [The canonical bidual map preserves norms](../../james-compactness-support/duality/canonical-bidual-isometry.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/DoubleDual.lean), inclusionInDoubleDual and dual_def, lines58–66; inclusionInDoubleDualLi for RCLike scalars, lines84–92.
