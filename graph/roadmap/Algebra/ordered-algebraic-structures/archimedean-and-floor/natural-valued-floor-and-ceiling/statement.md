# Natural-valued floor and ceiling

Let $R$ be a semiring equipped with a partial order, and write $\bar n$ for the image of a natural number $n$ in $R$. A natural-valued floor and ceiling structure consists of two maps $F,C:R\to\mathbb N$. If $a<0$, then $F(a)=0$. For $0\le a$, one has $n\le F(a)$ exactly when $\bar n\le a$. For every $a$, one has $C(a)\le n$ exactly when $a\le\bar n$.

Source: Mathlib, [`FloorSemiring`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Floor/Defs.lean#L59 "FloorSemiring").
