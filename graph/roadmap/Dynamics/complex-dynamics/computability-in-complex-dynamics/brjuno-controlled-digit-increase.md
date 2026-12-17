# A late digit replacement gives a controlled Brjuno increase

Write $[c_1,c_2,\ldots]$ for the simple continued fraction with positive integer digits $c_i$ and integer part zero. For $x=[c_1,c_2,\ldots]$, put $\eta_i(x)=[c_i,c_{i+1},\ldots]$ for $i\ge1$. The Yoccoz Brjuno value $\mathcal B(x)$ is the sum over $i\ge1$ of $(\prod_{j=1}^{i-1}\eta_j(x))\log(1/\eta_i(x))$, with natural logarithm and empty product $1$. This sum is finite when all but finitely many digits are $1$.

Let $n$ be a positive integer, let $a_1,\ldots,a_n$ be positive integer digits, and set $\omega=[a_1,\ldots,a_n,1,1,\ldots]$. Given a real $\varepsilon>0$ and a positive integer $L$, there are positive integers $m>L$ and $N$ such that, if $\beta$ is formed by replacing only the $(n+m)$-th digit of $\omega$ with $N$, then

$$
\mathcal B(\omega)+\varepsilon<\mathcal B(\beta)<\mathcal B(\omega)+2\varepsilon.
$$

## Depends on

None.

## Proof depends on

- [Increasing one continued-fraction digit makes its Brjuno summand diverge](brjuno-single-digit-divergence.md)
- [At a late position, successive digit increments give uniformly small Brjuno increases](brjuno-adjacent-digit-increment-bound.md)

## Sources

- I. O. Shevchenko and M. Yampolsky, "Computability of Brjuno-like functions", Canadian Journal of Mathematics (2025), doi:10.4153/S0008414X2510179X; arXiv:2501.04195v1, Section 2.2, equation (2.1), p. 4; Section 4.1, Lemma 4.1 and the observation that the position can be taken arbitrarily late, p. 9; proof in Appendix A.4, pp. 33–39; specialized to the Yoccoz Brjuno function.
