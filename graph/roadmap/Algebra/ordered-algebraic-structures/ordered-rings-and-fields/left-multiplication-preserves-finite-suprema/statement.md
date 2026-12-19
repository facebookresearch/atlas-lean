# Left multiplication preserves finite suprema

Let $R$ have a linear order with least element and a semiring structure not required to have a one or associative multiplication. Assume its additive order is canonical: $x\le y$ exactly when $y=x+d$ for some $d\in R$. For a finite index set $S$, a family $f:S\to R$ and $a\in R$, left multiplication by $a$ sends the supremum of the values $f(i)$ to the supremum of the values $af(i)$. For empty $S$ both suprema are taken with the least element as the empty supremum.

Source: Mathlib, [`Finset.mul_sup₀`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Finset.lean#L51 "Finset.mul_sup₀").
