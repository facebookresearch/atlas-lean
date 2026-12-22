# Evaluation after mapping the coefficients and the argument

Let $R,S$ be semirings with identity, not necessarily commutative, and let $f:R\to S$ be a unital semiring homomorphism. For $p\in R[X]$ write $f_*p\in S[X]$ for the polynomial obtained by applying $f$ to every coefficient. For every $x\in R$,

$$
(f_*p)(f(x))=f(p(x)).
$$

Evaluation uses coefficients on the left: the term with coefficient $a_i$ and exponent $i$ contributes $a_i x^i$ to $p(x)$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.eval_map_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L577-L578), with evaluation as in [`Polynomial.eval_eq_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L255-L257).
