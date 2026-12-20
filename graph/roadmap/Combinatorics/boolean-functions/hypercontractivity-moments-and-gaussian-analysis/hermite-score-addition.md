# Hermite scores expand explicitly after a shift or a variance-preserving mixture

Write $H_n$ for the probabilists' Hermite polynomial, without factorial normalization.
For any real $x,y$, translating $y$ by $x$ gives the binomial sum with terms
$x^iH_{n-i}(y)$. If real $a,b$ satisfy $a^2+b^2=1$, evaluating $H_n$ at $ax+by$
instead gives the binomial sum with terms $a^i b^{n-i}H_i(x)H_{n-i}(y)$.
Both identities include order zero.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 11.11, p. 371, which asks for translation of the probabilists’ Hermite polynomials and the corresponding addition formula for normalized Hermite polynomials with square-root weights. Both are proved here, with the mixture written in the equivalent unnormalized binomial convention and permitting signed weights on the unit circle.
