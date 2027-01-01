# Increasing one continued-fraction digit makes its Brjuno summand diverge

Write $[c_1,c_2,\ldots]$ for the simple continued fraction with positive integer digits $c_i$ and integer part zero. For $x=[c_1,c_2,\ldots]$, write $\eta_i(x)=[c_i,c_{i+1},\ldots]$ for $i\ge1$. The Yoccoz Brjuno value $\mathcal B(x)$ is the sum over $i\ge1$ of $(\prod_{j=1}^{i-1}\eta_j(x))\log(1/\eta_i(x))$, with natural logarithm, empty product $1$, and value $+\infty$ if the partial sums are unbounded.

Fix positive integers $n,m$ and positive integer digits $a_1,\ldots,a_n$. Put $r=n+m$. For each positive integer $N$, form $\beta_N$ by replacing only the $r$-th digit of $[a_1,\ldots,a_n,1,1,\ldots]$ with $N$. The $r$-th summand of $\mathcal B(\beta_N)$ tends to $+\infty$ as $N\to\infty$. Since all summands are nonnegative, $\mathcal B(\beta_N)$ also tends to $+\infty$.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. O. Shevchenko and M. Yampolsky, "Computability of Brjuno-like functions", Canadian Journal of Mathematics (2025), doi:10.4153/S0008414X2510179X; arXiv:2501.04195v1, Section 2.2, equation (2.1), p. 4; Appendix A.4, Lemma A.10 and its proof, pp. 38–39, specialized to the Yoccoz Brjuno function.
