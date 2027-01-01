# At a late position, successive digit increments give uniformly small Brjuno increases

Write $[c_1,c_2,\ldots]$ for the simple continued fraction with positive integer digits $c_i$ and integer part zero. For $x=[c_1,c_2,\ldots]$, let $\eta_i(x)=[c_i,c_{i+1},\ldots]$ for $i\ge1$, and define the Yoccoz Brjuno value by

$$
\mathcal B(x)=\sum_{i=1}^{\infty}\left(\prod_{j=1}^{i-1}\eta_j(x)\right)\log\frac{1}{\eta_i(x)}.
$$

The logarithm is natural, the empty product is $1$, and the sum is finite for expansions ending in infinitely many consecutive ones, since the summands then have a geometric tail. Let $n$ and $L$ be positive integers, let $a_1,\ldots,a_n$ be positive integer digits, and let $\varepsilon>0$ be real. There is an integer $m>L$ such that, if $\beta_N$ is formed by replacing only the $(n+m)$-th digit of $[a_1,\ldots,a_n,1,1,\ldots]$ with $N$, then for every positive integer $N$,

$$
\mathcal B(\beta_{N+1})-\mathcal B(\beta_N)<\varepsilon.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- I. O. Shevchenko and M. Yampolsky, "Computability of Brjuno-like functions", Canadian Journal of Mathematics (2025), doi:10.4153/S0008414X2510179X; arXiv:2501.04195v1, Section 2.2, equation (2.1), p. 4; Appendix A.4, Lemmas A.6–A.9, pp. 33–38, using Appendix A.2, Lemmas A.2–A.4, pp. 24–28; specialized to the Yoccoz Brjuno function.
