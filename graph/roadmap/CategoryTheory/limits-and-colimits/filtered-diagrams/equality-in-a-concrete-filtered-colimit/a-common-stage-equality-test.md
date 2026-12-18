# A common-stage equality test

Let $J$ be filtered or empty and let $C$ be a concrete category whose forgetful functor preserves $J$-shaped colimits. Let $F:J\to C$ have a colimit. Elements $x\in F(i)$ and $y\in F(j)$ have the same image in the underlying type of the colimit exactly when there are arrows $a:i\to k$ and $b:j\to k$ with $F(a)(x)=F(b)(y)$.

Source: Mathlib, [`CategoryTheory.Limits.colimit_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/ConcreteCategory/Filtered.lean#L42 "CategoryTheory.Limits.colimit_eq_iff").
