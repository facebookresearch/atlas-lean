# The multiset of polynomial roots in the coefficient domain

Let $R$ be a commutative integral domain with identity and $p\in R[X]$. The **root multiset** of $p$ is a finite multiset of elements of $R$. For $p\ne0$, each $a\in R$ occurs as many times as the largest integer $j\ge0$ for which $(X-a)^j$ divides $p$ in $R[X]$. A root outside $R$ is not an entry. The zero polynomial is assigned the empty multiset.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Polynomial.roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L49-L58 "Polynomial.roots"), [`Polynomial.roots_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L67-L69 "Polynomial.roots_zero"), [`Polynomial.count_roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L95-L100 "Polynomial.count_roots"), [`Polynomial.le_rootMultiplicity_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L563-L570 "Polynomial.le_rootMultiplicity_iff").
