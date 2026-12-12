# Coefficients of a rational function by pole

Let $F$ be a complex rational function holomorphic at $0$. Let $A$ be its set of finite poles, and for $\alpha\in A$ let $m_\alpha$ be the pole order. Write the principal part at $\alpha$ in the normalisation $\sum_{j=1}^{m_\alpha}c_{\alpha,j}(1-z/\alpha)^{-j}$, and let $Q$ be the polynomial remaining after subtracting these principal parts from $F$. For every $n\ge 0$,

$$[z^n]F(z)=[z^n]Q(z)+\sum_{\alpha\in A}\alpha^{-n}P_\alpha(n),\qquad P_\alpha(n)=\sum_{j=1}^{m_\alpha}c_{\alpha,j}\binom{n+j-1}{j-1}.$$

Here each $P_\alpha$ is a complex polynomial in $n$ of degree exactly $m_\alpha-1$. Once $[z^n]Q(z)=0$ beyond the polynomial part, the pole sum is exact. If there are no poles, $F=Q$ and the sum is empty.


## Expansion

Start with a reduced quotient of complex polynomials whose denominator is nonzero at $0$. To obtain the actual pole orders, factor the denominator and use the nonvanishing numerator at each root; identify the nonzero top principal coefficient by the local quotient. Use the proved [`Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/PartialFractions.lean#L339) after extracting the leading scalar and factoring into powers of pairwise coprime monic factors. The coefficient-extraction prerequisite is [`Complex.one_div_sub_pow_hasFPowerSeriesOnBall_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Binomial.lean#L174), rescaled for $(1-z/\alpha)^{-j}$. Attach those two existing results and the pole-order characterisation before closing the expansion. The factor with $j=m_\alpha$ is the only term of degree $m_\alpha-1$ in $n$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.5.1, Theorem IV.9, equation (28) and its proof, p. 256](https://ac.cs.princeton.edu/home/AC.pdf).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.1, equation (3.1) and the decomposition before Proposition 3.1, pp. 76–77](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
