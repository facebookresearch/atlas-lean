# Cyclotomic polynomials by change of coefficients

Let $R$ be a ring with identity, not necessarily commutative, and $n\ge0$ an integer. For $n>0$, take the integer polynomial whose image in $\mathbb C[X]$ is

$$
\prod_{\zeta}(X-\zeta),
$$

where each complex root of unity of order exactly $n$ occurs once. The **cyclotomic polynomial** $\Phi_{n,R}$ is obtained by sending each integer coefficient to its image under $\mathbb Z\to R$. At index zero the convention is $\Phi_{0,R}=1$.

## Sources

- Mathlib: [Polynomial.cyclotomic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L227 "Polynomial.cyclotomic").
- Mathlib: [Polynomial.int_coeff_of_cyclotomic'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L178 "Polynomial.int_coeff_of_cyclotomic'") and [Polynomial.unique_int_coeff_of_cycl](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L214 "Polynomial.unique_int_coeff_of_cycl") for the integer polynomial in the complex case.
