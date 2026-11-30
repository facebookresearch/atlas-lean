# Pólya–Aeppli measure

The geometric compound Poisson measure on $\mathbb N$, with nonnegative Poisson
mean $\nu$ and geometric parameter $p\in[0,1]$.
For $p<1$, take $N\sim\operatorname{Poisson}(\nu)$ independent of i.i.d. shifted
geometric variables $M_i$ with
$\mathbb P(M_i=m)=(1-p)p^{m-1}$ for $m\ge1$, and form $\sum_{i=1}^N M_i$.
The empty sum is zero. The construction mixes the finite product measures over $N$;
`unitInterval.symm p` supplies Mathlib's success probability $1-p$, and each geometric
variable is shifted by one. At $p=1$, Mathlib uses a point mass at zero for
`geometricMeasure 0`, so each shifted variable is one and the compound measure is
$\operatorname{Poisson}(\nu)$. This library boundary convention is outside the Feller
ancestor theorem's range $p<1$.
