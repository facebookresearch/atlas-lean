# Compact and bounded operator convergence agree for Montel domains

If E is Hausdorff locally convex with the closed-bounded-compact property and F is a real or complex topological vector space, the identity carrier map L_b(E,F)→L_c(E,F) is a continuous linear isomorphism. No completeness hypothesis on F or barrelledness hypothesis on E is required for this comparison.

## Proof sketch

Compact sets are bounded, giving one direction. The closure of a bounded set is bounded and compact by the source property, so its compact seminorm controls bounded convergence in the other direction.

## Depends on

- [The closed-bounded-compact property](closed-bounded-compact-space.md)
- [The bounded-convergence operator topology](../duality/bounded-convergence-operator-space.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Montel.lean), ContinuousLinearEquiv.toCompactConvergenceCLM and its proof, lines99–120.
