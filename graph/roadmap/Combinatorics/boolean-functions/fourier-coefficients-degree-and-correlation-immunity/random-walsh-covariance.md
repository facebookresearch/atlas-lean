# At common bias, distinct random Walsh coefficients have zero covariance

At each of the $2^n$ cube inputs sample a Bernoulli entry, with pairwise independent
entries and possibly different means $p_x$. The covariance at frequencies $S,T$ is
$2^{-2n}\sum_x p_x(1-p_x)\chi_S(x)\chi_T(x)$. In particular a common bias $p$ makes
distinct coefficients uncorrelated and gives every coefficient variance $2^{-n}p(1-p)$.
This is an assertion of uncorrelatedness, not independence of coefficients.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 6.1, p. 163, in the independently p-biased truth-table model of Proposition 6.1, p. 143. The exercise asks for each coefficient variance. The covariance formula for independent entries with arbitrary Bernoulli parameters, and the diagonal specialization, are proved here.
