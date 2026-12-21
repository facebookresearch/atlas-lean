# Evaluation of a composite polynomial proceeds from the inside out

Let $R$ be a semiring, $S$ a commutative semiring, $f:R\to S$ a unital semiring homomorphism, $x\in S$, and $p,q\in R[X]$. Write $E_f(p,x)$ for evaluation after applying $f$ to each coefficient of $p$. For polynomial substitution $p\circ q$, one has $E_f(p\circ q,x)=E_f(p,E_f(q,x))$.

Source: Mathlib, [`Polynomial.eval₂_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Degree.lean#L204 "Polynomial.eval₂_comp").
