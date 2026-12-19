# Cumulative lineage occupation times from first-coalescence means

**Lemma (Polanski, Bobrowski and Kimmel, as cited in Bhaskar and Song, proof of Lemma 1, equation (8)).** Let $n\ge 2$, and consider Kingman's coalescent under a positive population-size history $\nu$ that is constant on each of finitely many pieces of $[0,\infty)$. For $2\le m\le n$, let $c_m$ be the mean time until the first coalescence in a sample of size $m$ under the same history. In the sample of size $n$, let $\psi_{n,k}$ be the expected total time spent with at least $k$ ancestral lineages, for $2\le k\le n$. Write $\lambda_\ell=\binom{\ell}{2}$ for $2\le\ell\le n$. Then

$$
\psi_{n,k}=\sum_{m=k}^{n} a_{km}c_m,\qquad
 a_{km}=\prod_{\substack{k\le\ell\le n\\\ell\ne m}}\frac{\lambda_\ell}{\lambda_\ell-\lambda_m},
$$

where an empty product is $1$.

In equation (8), $\psi_{n,k}$ is the sum of the mean holding times in states $k$ through $n$. As Bhaskar and Song note immediately after that equation, the coefficient matrix in increasing index order is upper triangular because the sum starts at $m=k$. Each diagonal entry is nonzero because the rates are positive and pairwise distinct. The system is therefore invertible: the cumulative occupation means and the first-coalescence means determine each other.

## Depends on

- [Piecewise-constant population-size history](../piecewise-history.md)

## Sources

- Polanski, Bobrowski and Kimmel (reference [35]) for the formula in equation (8), as cited by A. Bhaskar and Y. S. Song, “Descartes' rule of signs and the identifiability of population demographic models from genomic variation data,” *Annals of Statistics* 42 (2014), 2469–2493, DOI 10.1214/14-AOS1264, Section 3, proof of Lemma 1, p. 13 of [arXiv v3](https://arxiv.org/pdf/1309.5056v3). Bhaskar and Song give the triangularity and invertibility argument in the paragraph immediately following equation (8).
