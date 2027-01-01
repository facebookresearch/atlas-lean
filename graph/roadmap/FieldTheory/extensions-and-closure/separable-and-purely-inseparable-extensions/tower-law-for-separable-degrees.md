# Tower law for natural-valued separable degrees

Let $F\subseteq E\subseteq K$ be a tower of fields in which $K/E$ is algebraic. For a field extension $L/M$, write $[L:M]_s$ for its [natural-valued separable degree](natural-valued-separable-degree-of-a-field-exten/counting-embeddings-with-a-natural-number-conven.md): the number of $M$-embeddings of $L$ into an algebraic closure of $L$, or $0$ if there are infinitely many. Then

$$
[E:F]_s\,[K:E]_s=[K:F]_s.
$$

## Sources

- Mathlib, [`Field.finSepDegree_mul_finSepDegree_of_isAlgebraic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/SeparableDegree.lean#L284-L287).
