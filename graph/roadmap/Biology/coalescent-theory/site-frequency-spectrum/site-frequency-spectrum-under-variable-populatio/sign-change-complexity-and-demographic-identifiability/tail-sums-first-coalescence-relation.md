# Tail sums of epoch means in terms of first-coalescence means

Let $n\ge 2$ be an integer and consider a variable-size coalescent with population-size function $\eta:\mathbb R_{\ge 0}\to\mathbb R_{>0}$ and pairwise coalescence rate $1/\eta(t)$. Assume that $T_{m,m}$ is integrable for every integer $2\le m\le n$, and let $c_m=E[T_{m,m}]<\infty$ be the [first-coalescence mean](../first-coal-mean.md) for a sample of size $m$.

For integers $2\le j\le n$, let $\varphi_{n,j}=E[T_{n,j}]$ be the [epoch means](../epoch-mean.md), and let $\psi_{n,k}=\sum_{j=k}^{n}\varphi_{n,j}$, for integers $2\le k\le n$, be their [tail sums](epoch-length-tail-sums.md), with $\psi_{n,n+1}=0$.

For $2\le k,m\le n$, define

$$
a_{km}=
\begin{cases}
\displaystyle
\frac{\prod_{\substack{k\le l\le n\\l\ne m}}\binom l2}
{\prod_{\substack{k\le l\le n\\l\ne m}}\left(\binom l2-\binom m2\right)},& k\le m\le n,\\[6pt]
0,&m<k.
\end{cases}
$$

Here $k,m,l$ are integers, $\binom l2$ is the binomial coefficient, and a product with no factors is $1$. Then

$$
\psi_{n,k}=\sum_{m=k}^{n}a_{km}c_m,\qquad 2\le k\le n.
$$

The case $n=2$ is included.

## Depends on

- [Epoch Mean](../epoch-mean.md)
- [Tail sums of epoch-length means](epoch-length-tail-sums.md)
- [Expected time to the first coalescence](../first-coal-mean.md)

## Proof depends on

None.

## Expansion

- Prove that $\psi_{n,k}=\sum_{m=k}^{n}a_{km}c_m$ for $2\le k\le n$ (used without proof in Bhaskar and Song, 2014, §3, proof of Lemma 1, eq. (8), citing A. Polanski, A. Bobrowski and M. Kimmel, “A note on distributions of times to coalescence, under time-dependent population size”, 2003).

## Sources

- A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*, The Annals of Statistics 42(6) (2014), 2469–2493, doi:10.1214/14-AOS1264. §2.1, eq. (3); §3, proof of Lemma 1, eq. (8) and the invertibility of $A$.
- Original result: A. Polanski, A. Bobrowski and M. Kimmel, *A note on distributions of times to coalescence, under time-dependent population size*, Theor. Popul. Biol. 63 (2003), 33–40, doi:10.1016/s0040-5809(02)00010-2.
