# Endpoint scaling of a uniform maximum

Let $X_1,X_2,\ldots$ be mutually independent, each uniform on $[0,1]$. For positive integers $n$, put $M_n=\max_{1\le i\le n}X_i$. At every real $x$ the endpoint-scaled maximum has the limit

$$
\lim_{n\to\infty}\Pr\bigl(n(M_n-1)\le x\bigr)=
\begin{cases} e^x,&x<0,\\ 1,&x\ge0.\end{cases}
$$

## Proof and contrast

The single-observation CDF at $1+x/n$ is zero below 0, equals $1+x/n$ on $[0,1]$, and is one above 1. The exact probability is therefore zero for $x<-n$, $(1+x/n)^n$ for $-n\le x\le0$, and one for $x>0$. At the two joining points it is respectively zero and one. For fixed $x<0$ and all large $n$, the upper-tail probability at $1+x/n$ is $-x/n$; use the [moving-cutoff criterion](maxima-tail-criterion.md) with $\tau=-x$. For $x\ge0$ the event already has probability one.

The limiting CDF is $G_{-1}(x+1)$ in the [GEV convention](gev-types.md), not $G_{-1}(x)$. Centering by $\log n$ would instead give $M_n-\log n\le1-\log n$ almost surely and a CDF tending to one at every fixed cutoff. Boundedness alone does not prescribe this $1/n$ scale.

## Depends on

- [Distribution functions](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)
- [Independent observations and their finite-dimensional product law](../../../foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)

## Proof depends on

- [Exact IID maximum law](iid-maximum.md)
- [Moving-cutoff tail criterion](maxima-tail-criterion.md)

## Sources

- [Richard A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), slide 7, example 1 (uniform law)](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=4)
- [QRM Tutorial, *Extreme value theory*, §5.1.1, Definition 5.2 (GEV support)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=5)
