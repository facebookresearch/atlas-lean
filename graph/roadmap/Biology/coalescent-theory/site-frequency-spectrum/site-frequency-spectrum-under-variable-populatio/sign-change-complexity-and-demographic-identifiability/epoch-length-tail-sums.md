# Tail sums of epoch-length means

Let $n\ge 2$ be an integer and let $\varphi_{n,j}=E[T_{n,j}]$, for integers $2\le j\le n$, be the [epoch means](../epoch-mean.md) in a variable-size coalescent. Define their tail sums by

$$
\psi_{n,k}=\sum_{j=k}^{n}\varphi_{n,j},\qquad 2\le k\le n,
$$

and define $\psi_{n,n+1}=0$.

## Depends on

- [Epoch Mean](../epoch-mean.md)

## Proof depends on

None.

## Sources

- A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*, The Annals of Statistics 42(6) (2014), 2469–2493, doi:10.1214/14-AOS1264. §2.2, proof of Lemma 1, definitions of $\psi_{n,k}$ and $\psi_{n,n+1}$ preceding eq. (8).
