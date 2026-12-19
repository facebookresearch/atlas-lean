# The axioms of an absolute value

Let $R,S$ be semirings, with a partial order on $S$. An absolute value is a multiplicative map $v:R→S$ such that $v(x)≥0$, $v(x)=0$ exactly when $x=0$, and $v(x+y)≤v(x)+v(y)$ for all $x,y$. Here $x,y\in R$; multiplicative means $v(xy)=v(x)v(y)$. Do not require $v(1)=1$ as additional data.

Source: Mathlib, [`AbsoluteValue`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/AbsoluteValue/Basic.lean#L36 "AbsoluteValue").
