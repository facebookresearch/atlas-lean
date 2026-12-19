# Termination of the hydra game

Let $r$ be a well-founded relation on a type $A$. On finite multisets of $A$, consider a step replacing one occurrence of $a$ by a finite multiset of elements each strictly below $a$ for $r$, with all other occurrences unchanged. The resulting step relation, with the new position below the old one, is well founded.

## Idea

The number of elements can grow after a move, so counting heads is not a decreasing measure. The multiset order tracks the smaller labels of all the replacements instead.

## Statements

- [Well-founded replacement of a multiset element](well-founded-replacement-of-a-multiset-element.md) (`WellFounded.cutExpand`)
