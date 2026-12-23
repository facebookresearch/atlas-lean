# Rounding with ties towards the ceiling

Let $R$ be a ring equipped with a linear order and integer floor and ceiling. For $x\in R$, write $r=x-\lfloor x\rfloor$ for its fractional part, casting the floor to $R$. The rounded integer is $\lfloor x\rfloor$ if $2r<1$ and $\lceil x\rceil$ otherwise.

Source: Mathlib, [`round`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Round.lean#L48 "round").
