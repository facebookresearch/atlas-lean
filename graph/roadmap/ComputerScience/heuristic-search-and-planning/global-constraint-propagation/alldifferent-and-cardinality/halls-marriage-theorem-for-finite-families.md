# Hall's marriage theorem for a finite family of finite sets

Let $I$ be a finite index set, let $A$ be a type with decidable equality, and let $T_i$ be a finite subset of $A$ for each $i\in I$. There is a choice of pairwise distinct representatives, one from each $T_i$, if and only if every subfamily has at least as many elements in its union as it has indices. In symbols,

$$
\left(\forall J\subseteq I,\quad |J|\le\left|\bigcup_{i\in J}T_i\right|\right)
\quad\Longleftrightarrow\quad
\left(\exists f:I\to A,\quad f\text{ is injective and }\forall i\in I,\ f(i)\in T_i\right).
$$

The ambient type $A$ need not be finite. Neither $I$ nor any $T_i$ is assumed nonempty; the condition includes the empty subfamily, whose union is empty.

## Sources

- Mathlib, [`Finset.all_card_le_biUnion_card_iff_existsInjective'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Hall/Finite.lean#L242 "Finset.all_card_le_biUnion_card_iff_existsInjective'"), in `Mathlib.Combinatorics.Hall.Finite`.
