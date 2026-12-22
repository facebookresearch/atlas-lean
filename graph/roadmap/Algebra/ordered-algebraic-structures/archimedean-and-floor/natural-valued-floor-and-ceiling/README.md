# Natural-valued floor and ceiling

Let $R$ be a semiring equipped with a partial order, and write $\bar n$ for the image of a natural number $n$ in $R$. A natural-valued floor and ceiling structure consists of two maps $F,C:R\to\mathbb N$. If $a<0$, then $F(a)=0$. For $0\le a$, one has $n\le F(a)$ exactly when $\bar n\le a$. For every $a$, one has $C(a)\le n$ exactly when $a\le\bar n$.

## Idea

In $\mathbb{Q}$ the integer floor of $-1/2$ is $-1$, but the natural floor is $0$. This is why the natural-floor adjunction only tests nonnegative inputs.

## Statements

- [Natural-valued floor and ceiling](statement.md) — `FloorSemiring`.

## In Mathlib

- [Floor after division by a natural number in a semifield — `Nat.floor_div_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Floor/Semifield.lean#L34 "Nat.floor_div_natCast")
- [For a nonnegative input, the interval criterion for natural floor — `Nat.floor_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Floor/Semiring.lean#L50 "Nat.floor_eq_iff")
- [Computing the natural floor after including a nonnegative element — `Nonneg.nat_floor_coe`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Nonneg/Floor.lean#L44 "Nonneg.nat_floor_coe")
