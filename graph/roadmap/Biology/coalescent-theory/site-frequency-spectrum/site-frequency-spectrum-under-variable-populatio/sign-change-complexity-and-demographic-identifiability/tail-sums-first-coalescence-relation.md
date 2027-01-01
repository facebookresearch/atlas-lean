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
- [Clock and epoch lengths of the variable-size coalescent](../deterministic-coalescent-time-change.md)

## Proof depends on

- [Mass at infinity, density and mean of the pairwise coalescence time under a variable population size](../pair-coalescence-time-under-variable-size.md)
- [Density of the time to reach $k-1$ lineages](epoch-end-density.md)
- [Change of variables formula for expected values](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [First-coalescence mean as a density integral](../first-coal-mean-eq-density.md)

## Sources

- A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*, The Annals of Statistics 42(6) (2014), 2469–2493, doi:10.1214/14-AOS1264. §2.1, eq. (3); §3, proof of Lemma 1, eq. (8) and the invertibility of $A$.
- Original result: A. Polanski, A. Bobrowski and M. Kimmel, *A note on distributions of times to coalescence, under time-dependent population size*, Theor. Popul. Biol. 63 (2003), 33–40, doi:10.1016/s0040-5809(02)00010-2.
- A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*, Ann. Statist. 42 (2014), electronic reprint arXiv:1309.5056v3, §2.1, p. 5, eqs. (1) and (3); §3, pp. 12–13, proof of Lemma 1, definitions of $\varphi_{n,j}$ and $\psi_{n,k}$ and eq. (8) with its coefficient formula.
- A. Polanski, A. Szczesna, M. Garbulowski and M. Kimmel, *Coalescence computations for large samples drawn from populations of time-varying sizes*, PLOS ONE 12(2) (2017), e0170701, doi:10.1371/journal.pone.0170701 (PMC5295683.1), Fig. 1 and Results, p. 3; Methods, pp. 13–14, eqs. (13)–(17). They obtain (16) from the densities in (14)–(15). Their $S_j$ is the duration $T_{n,j}$, whereas their $T_k$ is the time from sampling until $k-1$ lineages remain. In (16)–(17), $E(T_k)$ is $\psi_{n,k}$, $e_m$ is $c_m$, and $A^n_{mk}$ is $a_{km}$ for $k\le m\le n$.
