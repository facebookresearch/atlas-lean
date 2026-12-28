# Polynomial evaluation along successive coefficient maps

Let $R$, $S$ and $T$ be semirings with identity, not necessarily commutative, and let $f:R\to S$ and $g:S\to T$ be unital semiring homomorphisms. Let $p=\sum_{i\ge 0}a_i X^i\in R[X]$, with only finitely many nonzero coefficients $a_i$, and let $x\in S$. Evaluating with coefficients on the left gives

$$
g\left(\sum_{i\ge 0} f(a_i)x^i\right)=\sum_{i\ge 0}(g\circ f)(a_i)\,g(x)^i.
$$

## Sources

- Mathlib, [`Polynomial.hom_eval₂`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Coeff.lean#L175-L176 "Polynomial.hom_eval₂") and [`Polynomial.eval₂_eq_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L58 "Polynomial.eval₂_eq_sum") for the order of the factors.
