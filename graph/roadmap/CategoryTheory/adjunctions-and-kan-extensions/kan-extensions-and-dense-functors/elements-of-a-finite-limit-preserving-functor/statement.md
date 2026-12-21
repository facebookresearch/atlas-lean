# Elements of a finite-limit-preserving functor

Let $C$ have finite limits and let $F:C\to\mathrm{Type}_w$ be a functor into types in universe $w$ that preserves finite limits. The category of elements has objects $(c,x)$ with $x\in F(c)$ and arrows $(c,x)\to(d,y)$ given by $u:c\to d$ with $F(u)(x)=y$. It is cofiltered: it is nonempty, each pair of objects has a common predecessor, and each parallel pair becomes equal after precomposition with some arrow.

Source: Mathlib, [`CategoryTheory.Functor.isCofiltered_elements`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/TypeValuedFlat.lean#L38 "CategoryTheory.Functor.isCofiltered_elements").
