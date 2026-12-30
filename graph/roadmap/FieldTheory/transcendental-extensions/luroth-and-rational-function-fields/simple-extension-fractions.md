# Elements of a simple extension as quotients of polynomial values

Let $E$ be a field extension of a field $K$, and let $u,z\in E$. Write $K(u)$ for the smallest subfield of $E$ containing $K$ and $u$. Then

$$
z\in K(u)\quad\Longleftrightarrow\quad
\text{there exist }P,Q\in K[y]\text{ such that }z=\frac{P(u)}{Q(u)}.
$$

Here division by zero has value zero, so the statement does not require $Q(u)\ne 0$. There is no algebraicity assumption on $u$.

## Sources

- Mathlib, [IntermediateField.mem_adjoin_simple_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean#L61-L64 "IntermediateField.mem_adjoin_simple_iff").
