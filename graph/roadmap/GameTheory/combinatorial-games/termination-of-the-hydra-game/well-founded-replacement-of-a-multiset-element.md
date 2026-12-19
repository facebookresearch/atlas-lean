# Well-founded replacement of a multiset element

Let $r$ be a well-founded relation on a type $A$. On finite multisets of $A$, consider a step replacing one occurrence of $a$ by a finite multiset of elements each strictly below $a$ for $r$, with all other occurrences unchanged. The resulting step relation, with the new position below the old one, is well founded.

Source: Mathlib, [`WellFounded.cutExpand`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Hydra.lean#L179 "WellFounded.cutExpand").
