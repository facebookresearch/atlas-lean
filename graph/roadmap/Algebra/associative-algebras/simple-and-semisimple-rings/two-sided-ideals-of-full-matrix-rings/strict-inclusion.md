# Strict inclusion is preserved by entrywise matrix ideals

Let $S$ be a nonempty finite index set, and let $R$ be a ring, not necessarily associative or unital. The operation sending a two-sided ideal to its entrywise ideal of $S$-by-$S$ matrices is strictly increasing: if $I$ and $J$ are two-sided ideals of $R$ with $I\subsetneq J$, then

$$M_S(I)\subsetneq M_S(J).$$

The assertion is about strict inclusion, not just inclusion. With no index positions there would be no matrix entry to distinguish the two ideals.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TwoSidedIdeal.matrix_strictMono_of_nonempty](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Ideal.lean#L257 "TwoSidedIdeal.matrix_strictMono_of_nonempty").
