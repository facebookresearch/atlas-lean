# Expected epoch lengths and first-coalescence means

Let $n\ge 2$ be an integer and consider a variable-size coalescent with population-size function $\eta:\mathbb R_{\ge 0}\to\mathbb R_{>0}$ and pairwise coalescence rate $1/\eta(t)$. Let $\varphi_{n,k}=E[T_{n,k}]$, for integers $2\le k\le n$, be the [epoch means](../epoch-mean.md). Assume that $T_{m,m}$ is integrable for every integer $2\le m\le n$, and let $c_m=E[T_{m,m}]<\infty$ be the [first-coalescence means](../first-coal-mean.md).

Let $\gamma_{n,b}$, for integers $1\le b\le n-1$, be the [expected branch lengths](../class-length.md) subtending $b$ leaves, and assume $0<\sum_{j=1}^{n-1}\gamma_{n,j}<\infty$. Under the infinite-sites model of mutation, let $\xi_{n,b}$ be the probability that a dimorphic site has $b$ mutant alleles and $n-b$ ancestral alleles; $(\xi_{n,1},\ldots,\xi_{n,n-1})$ is the expected sample frequency spectrum.

Let $M=(m_{bk})$, for $1\le b\le n-1$ and $2\le k\le n$, be the matrix of the [Griffiths–Tavaré kernel](../sfs-kernel.md), so that $\gamma=M\varphi$ ([class length](../class-length.md)), where $\gamma=(\gamma_{n,1},\ldots,\gamma_{n,n-1})^{\mathsf T}$ and $\varphi=(\varphi_{n,2},\ldots,\varphi_{n,n})^{\mathsf T}$, and let $\psi_{n,k}=\sum_{j=k}^{n}\varphi_{n,j}$, $\psi$, $c$ and $A$ be as in the [tail-sum/first-coalescence relation](tail-sums-first-coalescence-relation.md). Then $\xi_{n,b}=\gamma_{n,b}/\sum_{j=1}^{n-1}\gamma_{n,j}$ for $1\le b\le n-1$, $M$ is invertible, and $c=A^{-1}\psi$ with $\varphi=M^{-1}\gamma$; in particular, $(\gamma_{n,1},\ldots,\gamma_{n,n-1})$ determines $(c_2,\ldots,c_n)$ uniquely. The determination of $(c_2,\ldots,c_n)$ from $(\xi_{n,1},\ldots,\xi_{n,n-1})$ up to a common positive multiplicative constant is Lemma 1 of [generalized Descartes rule and sign-change complexity of population size families](generalized-descartes-rule-and-sign-change-complexity.md).

## Depends on

- [Epoch Mean](../epoch-mean.md)
- [Expected time to the first coalescence](../first-coal-mean.md)
- [Class Length](../class-length.md)
- [Griffiths–Tavaré kernel](../sfs-kernel.md)
- [Tail sums of epoch-length means](epoch-length-tail-sums.md)
- [Epoch tail sums determine first-coalescence means](tail-sums-first-coalescence-relation.md)
- [Expected site frequency spectrum under variable population size](../variable-sfs.md)
- [Expected SFS under a variable population size](../integral-sfs-of-indep.md)
- [Expected number of segregating sites](../../../kingman-s-coalescent-and-watterson-s-estimator/integral-seg-sites.md)
- [Generalized Descartes rule and sign-change complexity of population size families](generalized-descartes-rule-and-sign-change-complexity.md)

## Proof depends on

- [The expected SFS determines the mean holding times](../eq-of-variable-sfs-eq.md)
- [Expected SFS under a variable population size](../integral-sfs-of-indep.md)
- [Class Length representation](../class-length-representation.md)
- [Sfs Matrix bijective](../sfs-matrix-bijective.md)
- [Griffiths–Tavaré kernel vanishes beyond the diagonal](../sfs-kernel-eq-zero-of-lt.md)
- [Positivity of the Griffiths–Tavaré kernel on the diagonal](../sfs-kernel-diag-pos.md)
- [Epoch tail sums determine first-coalescence means](tail-sums-first-coalescence-relation.md)
- Bhaskar–Song, §2.2, proof of Lemma 1, the identity $\xi_{n,b}=\gamma_{n,b}/\sum_{j=1}^{n-1}\gamma_{n,j}$.

## Expansion

1. Find a settled source for the following claim about [segregating sites and mutation rate](../../../kingman-s-coalescent-and-watterson-s-estimator/integral-seg-sites.md). If mutations occur at a known rate $\theta/2>0$ per unit of the coalescent time scale in which $T_{m,m}$ and $c_m$ are measured, the absolute expected counts $(\theta/2)\gamma_{n,b}$ of segregating sites subtending $b$ leaves determine $(c_2,\ldots,c_n)$ exactly; the normalized spectrum $(\xi_{n,1},\ldots,\xi_{n,n-1})$ alone cannot determine the common positive multiplicative constant, even with $\theta$ known. The passages in §2.2, Lemma 1 and its proof establish unique recovery from branch lengths and recovery up to a common positive factor from the normalized spectrum; they do not state this mutation-rate claim or the assertion about determining that factor with $\theta$ known.
2. Define the infinite-sites mutation model on the genealogy and dimorphic sites, and state and source the identity $\xi_{n,b}=\gamma_{n,b}/\sum_{j=1}^{n-1}\gamma_{n,j}$, which Bhaskar–Song, §2.2, proof of Lemma 1, state without proof. Main's [site law](../site-law.md) and [site masses](../site-mass.md) carry the normalized class lengths $\gamma_{n,b}/\sum_{j}\gamma_{n,j}$.

## Sources

- A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*, The Annals of Statistics 42(6) (2014), 2469–2493, doi:10.1214/14-AOS1264. §2.1, coalescent definitions and eq. (3); §2.2, Lemma 1 and its proof, eqs. (7) and (8).
