# Tower law for natural-valued inseparable degrees

Let $F\subseteq E\subseteq K$ be a tower of fields in which $E/F$ is algebraic. For a field extension $L/M$, write $[L:M]_i$ for its [natural-valued inseparable degree](natural-valued-inseparable-degree.md): the dimension of $L$ over the subfield of elements separable over $M$, or $0$ if this dimension is infinite. Then

$$
[E:F]_i\,[K:E]_i=[K:F]_i.
$$

## Sources

- Mathlib, [`Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Tower.lean#L204-L207).
