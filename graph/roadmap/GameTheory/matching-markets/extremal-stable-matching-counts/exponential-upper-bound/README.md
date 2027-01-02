# Exponential upper bound for stable matchings

With the same positive number of agents on each side and complete strict
preferences, the maximum number of stable bijections is at most a fixed
constant raised to the number of agents on one side.

## Idea

The rotation poset replaces the choice of a matching by a choice of a
downset. The chains come from individual agents, so the mixing parameter
counts both sides, not just one.

## Statements

- [An exponential upper bound for the maximum number of stable matchings](exponential-bound-for-the-maximum-count.md)
- [Mixing poset](mixing-poset.md)
- [Exponential bound on the downsets of a mixing poset](downset-count-of-a-mixing-poset.md)
- [Large mixing posets have an element with many elements above and below it](critical-elements-of-mixing-posets.md)
- [Stable matching counts as downset counts](stable-matching-count-as-a-downset-count.md)
- [Rotations and the rotation poset of a preference profile](rotations-and-the-rotation-poset.md)
- [A couple belongs to at most one rotation](a-pair-lies-in-at-most-one-rotation.md)
- [Women skipped by a rotation are not stable partners](women-skipped-by-a-rotation-are-not-stable-partners.md)
- [Stable matchings correspond to downsets of the rotation poset](stable-matchings-correspond-to-downsets-of-the-rotation-poset.md)
- [Rotations that share an agent are comparable](rotations-sharing-an-agent-are-comparable.md)
- [A set of rotations involves many agents](rotation-sets-involve-many-agents.md)

## In Mathlib

- [IsChain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Preorder/Chain.lean#L51 "IsChain")
- [IsLowerSet](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Defs/Unbundled.lean#L272 "IsLowerSet")
- [Finset.exists_mem_eq_sup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L769 "Finset.exists_mem_eq_sup")
- [pow_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L454 "pow_mul")

## Sources

- Anna R. Karlin, Shayan Oveis Gharan and Robbie Weber, [*A Simply Exponential Upper Bound on the Maximum Number of Stable Matchings*](https://arxiv.org/abs/1711.01032v2), arXiv:1711.01032v2, Theorems 1.1, 2.5 and 2.6, pp. 2, 5–6; §4, p. 9. Accepted to STOC 2018 ([accepted-papers list](https://acm-stoc.org/stoc2018/STOC-2018-Accepted.html) read 20 December 2026).
