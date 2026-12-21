# Valuation of a nonzero scalar from a finite field

Let $F$ be a finite field, $A$ a ring with an $F$-algebra structure, and $v$ a valuation $A\to\Gamma$, where $\Gamma$ is a linearly ordered commutative monoid with zero. Thus $v$ preserves zero, one and multiplication, and $v(x+y)\leq\max\{v(x),v(y)\}$ for $x,y\in A$. For every nonzero $a\in F$, the structure map $i:F\to A$ satisfies $v(i(a))=1$. In particular the conclusion is about the image of the scalar, not about arbitrary nonzero elements of $A$.

Source: Mathlib, [FiniteField.valuation_algebraMap_eq_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Valuation.lean#L25 "FiniteField.valuation_algebraMap_eq_one").
