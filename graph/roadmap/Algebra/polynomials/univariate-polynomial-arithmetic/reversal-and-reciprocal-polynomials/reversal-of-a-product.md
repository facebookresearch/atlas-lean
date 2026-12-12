# Reversal of a product with nonvanishing leading product

Let $f,g\in R[X]$ for a unital semiring $R$. Assume that their leading coefficients, multiplied in this order, satisfy $\operatorname{lc}(f)\operatorname{lc}(g)\ne0$. Reversal through each polynomial’s own degree then satisfies

$$\operatorname{rev}(fg)=\operatorname{rev}(f)\operatorname{rev}(g).$$

The assumption concerns this pair alone. Multiplication in $R$ need not be commutative or free of zero divisors.

## Sources

- Jayadev Acharya, Hirakendu Das, Olgica Milenkovic, Alon Orlitsky and Shengjun Pan, [*String Reconstruction from Substring Compositions*](https://arxiv.org/pdf/1403.2439v1), arXiv:1403.2439v1 (2014), §6, property R2, p. 7, for multiplicativity with integer coefficients, restricted to one variable. The particular leading-coefficient condition covers semirings with zero divisors as well.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.reverse_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L269 "Polynomial.reverse_mul").
