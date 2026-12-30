# Tail sums of epoch-length means

In a variable-size Kingman coalescent starting with $n\ge 2$ lineages, let $T_{n,j}$ be the time spent with exactly $j$ lineages. For integers $2\le j\le n$, write $\varphi_{n,j}=E[T_{n,j}]$ for the finite [epoch means](../epoch-mean.md). Define their tail sums by

$$
\psi_{n,k}=\sum_{j=k}^{n}\varphi_{n,j},\qquad 2\le k\le n,
$$

and define $\psi_{n,n+1}=0$.

The same sum is defined for any size function $\eta:\mathbb R\to\mathbb R$ and nonnegative integers $n,k$, with zero for an empty sum. Each term is the raw occupation integral, taken as zero if its integrand is not integrable. The expectation interpretation above applies when the size is positive with locally integrable reciprocal on $[0,\infty)$ and the occupation probabilities are integrable.

## Sources

- A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*, The Annals of Statistics 42(6) (2014), 2469–2493, doi:10.1214/14-AOS1264. §3, proof of Lemma 1, definitions of $\psi_{n,k}$ and $\psi_{n,n+1}$ preceding eq. (8) (not read; unverified).
