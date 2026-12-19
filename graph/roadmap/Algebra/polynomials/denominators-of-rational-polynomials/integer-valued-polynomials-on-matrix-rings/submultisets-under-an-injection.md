# Submultisets under an injection

Let $i:A\to B$ be injective, and let $s,t$ be finite multisets of elements of $A$. Write $i_*s$ for the multiset obtained by applying $i$ to each occurrence in $s$. Then

$$
i_*s\le i_*t\quad\Longleftrightarrow\quad s\le t,
$$

where $s\le t$ means that each element occurs at most as often in $s$ as in $t$. The multisets may be empty.

## Sources

- Mathlib, [`Multiset.map_le_map_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Multiset/Filter.lean#L388-L392 "Multiset.map_le_map_iff"). For the conventions in the statement: [`Multiset.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Multiset/MapFold.lean#L45-L46 "Multiset.map"), [`Multiset.le_iff_count`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Multiset/Count.lean#L196 "Multiset.le_iff_count").
