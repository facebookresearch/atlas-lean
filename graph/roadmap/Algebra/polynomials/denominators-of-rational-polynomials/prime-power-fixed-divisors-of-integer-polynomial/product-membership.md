# A product of elements in a product of ideals

Let $R$ be a commutative semiring with identity and $S$ a finite subset of an index set $A$. For each $i\in A$, let $I_i$ be an ideal of $R$ and $x_i\in R$. If $x_i\in I_i$ for every $i\in S$, then

$$
\prod_{i\in S}x_i\in\prod_{i\in S}I_i.
$$

For $S=\varnothing$ the two products are $1$ and the unit ideal $R$, respectively.

## Sources

- Mathlib: [`Ideal.prod_mem_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L555 "Ideal.prod_mem_prod").
