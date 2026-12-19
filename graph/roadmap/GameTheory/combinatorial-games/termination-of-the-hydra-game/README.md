# Termination of the hydra game

Let $A$ be a type of labels and let $r$ be a well-founded relation on $A$: one cannot descend forever by going from $a$ to $b$ with $r(b,a)$. A position is a finite multiset of labels, so a label may occur more than once. A move removes one occurrence of $a$ and replaces it by any finite multiset of labels $b$ satisfying $r(b,a)$. The replacement may be empty; all other occurrences stay unchanged. The move relation, with the new position below the old one, is well founded: no play can continue indefinitely.

## Idea

The number of elements can grow after a move, so counting heads is not a decreasing measure. The multiset order tracks the smaller labels of all the replacements instead.

## Statements

- [Well-founded replacement of a multiset element](well-founded-replacement-of-a-multiset-element.md) (`WellFounded.cutExpand`)
