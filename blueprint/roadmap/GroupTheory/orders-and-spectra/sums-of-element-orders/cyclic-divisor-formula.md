# Divisor formula for the sum of element orders of a cyclic group

For every positive integer $n$,

$$
\psi(C_n)=\sum_{d\mid n}d\,\varphi(d),
$$

where the sum ranges over the positive divisors of $n$ and $\varphi$ is Euler's totient function. For $n=1$, this is $1=1\cdot\varphi(1)$.

Partition the elements of $C_n$ by their orders: for each divisor $d$ of $n$, exactly $\varphi(d)$ elements have order $d$.

## Expansion

Statement prerequisites:

- [Sum of element orders](sum-of-element-orders.md)
- [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md)

Proof prerequisites:

- [Elements of a given order in a finite cyclic group](../counts-of-elements-of-each-order/cyclic-order-count.md)
- [Lagrange's theorem](../../group-basics/lagrange-theorem.md)

## Sources

- The order-counting identity is Mathlib's [`IsCyclic.card_orderOf_eq_totient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L155 "IsCyclic.card_orderOf_eq_totient"). Summing this count weighted by the element order gives the displayed divisor formula.
