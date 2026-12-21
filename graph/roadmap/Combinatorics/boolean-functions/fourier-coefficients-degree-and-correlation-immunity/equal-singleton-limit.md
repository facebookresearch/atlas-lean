# Equal singleton correlations limit the first Fourier level

Let a sign-valued rule on $n>0$ independent fair bits have the same Fourier coefficient on
every singleton. Its first-level weight, the sum of those squared coefficients, is at most
$1/W_{\lfloor(n-1)/2\rfloor}$, where $W_k$ is the product for $j=1,\dots,k$ of
$(2j)^2/((2j-1)(2j+1))$. These bounds converge to $2/\pi$ as the input length grows.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Proposition 2.58, p. 60. The book states the asymptotic upper bound; the finite expression using Wallis products that witnesses its error term is proved here.
