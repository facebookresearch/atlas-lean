# A common-stage equality test

Let $J$ be filtered or empty, and let $U:C\to\mathrm{Type}$ be the underlying-type functor of a concrete category. Suppose $U$ preserves $J$-shaped colimits and $F:J\to C$ has a colimit. For objects $i,j$ of $J$, elements $x\in U(F(i))$ and $y\in U(F(j))$ have the same image in the underlying type of the colimit exactly when there are an object $k$ and arrows $a:i\to k$, $b:j\to k$ with $U(F(a))(x)=U(F(b))(y)$.

Source: Mathlib, [`CategoryTheory.Limits.colimit_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/ConcreteCategory/Filtered.lean#L42 "CategoryTheory.Limits.colimit_eq_iff").
