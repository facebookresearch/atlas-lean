# Commutation of first-kind Dickson polynomials under composition

Let $R$ be a commutative ring with identity. Write $D_j$ for the first-kind Dickson polynomial of index $j$ at parameter one, given by $D_0=2$, $D_1=X$ and $D_{j+2}=XD_{j+1}-D_j$ for natural numbers $j$. For all natural numbers $m,n$, including zero,

$$
D_m\circ D_n=D_n\circ D_m\qquad\text{in }R[X].
$$

Here $P\circ Q$ means substitution of $Q$ for the indeterminate in $P$.

## Sources

- Mathlib, [`Polynomial.dickson_one_one_comp_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L197-L199 "Polynomial.dickson_one_one_comp_comm"). For the notation: [`Polynomial.dickson`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L64-L67 "Polynomial.dickson"), [`Polynomial.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L378-L379 "Polynomial.comp").
