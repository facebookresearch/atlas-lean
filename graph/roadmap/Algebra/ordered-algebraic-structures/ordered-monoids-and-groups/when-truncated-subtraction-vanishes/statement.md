# When truncated subtraction vanishes

Let $M$ be an additive commutative monoid with a partial order that is canonical: $a\le b$ precisely when $b=a+d$ for some $d\in M$. Suppose subtraction satisfies $a-b\le c$ if and only if $a\le c+b$ for all $a,b,c\in M$. Then $a-b=0$ if and only if $a\le b$.

Source: Mathlib, [`tsub_eq_zero_iff_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Sub/Basic.lean#L34 "tsub_eq_zero_iff_le").
