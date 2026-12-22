# Swap symmetry of antidiagonal products

Let $M$ be a commutative monoid and $f:\mathbb N\times\mathbb N\to M$ a function on all ordered pairs of natural numbers. For any $n\in\mathbb N$, its antidiagonal consists of the pairs $(i,j)$ with $i+j=n$. The product of $f(j,i)$ over this finite set equals the product of $f(i,j)$ over the same set. For $n=0$ the only pair is $(0,0)$, so both products consist of the single factor $f(0,0)$.

Source: Mathlib, [`Finset.Nat.prod_antidiagonal_swap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/NatAntidiagonal.lean#L37 "Finset.Nat.prod_antidiagonal_swap").
