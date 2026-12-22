# Well-founded replacement of a multiset element

Let $A$ be a type of labels and let $r$ be a well-founded relation on $A$: one cannot descend forever by going from $a$ to $b$ with $r(b,a)$. A position is a finite multiset of labels, so a label may occur more than once. A move removes one occurrence of $a$ and replaces it by any finite multiset of labels $b$ satisfying $r(b,a)$. The replacement may be empty; all other occurrences stay unchanged. The move relation, with the new position below the old one, is well founded: no play can continue indefinitely.

Source: Mathlib, [`WellFounded.cutExpand`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Hydra.lean#L179 "WellFounded.cutExpand").
