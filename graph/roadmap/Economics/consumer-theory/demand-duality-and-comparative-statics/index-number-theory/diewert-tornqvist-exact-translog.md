# Tornqvist index is exact for translog

The Törnqvist quantity index equals the ratio of a linearly homogeneous translog aggregator at the observed bundles whenever these bundles are optimal at observed prices. The proof rests on an exact identity for quadratic functions.

**Setting.** Let $f:\mathbb{R}^N_{++}\to\mathbb{R}_{++}$ be a homogeneous translog aggregator,

$$
\ln f(q)=\alpha_0+\sum_{n}\alpha_n\ln q_n+\tfrac12\sum_{n,m}\gamma_{nm}\ln q_n\ln q_m ,
$$

with $\sum_n\alpha_n=1$, $\gamma_{nm}=\gamma_{mn}$ and $\sum_m\gamma_{nm}=0$ for each $n$, so $f$ is linearly homogeneous. For $t\in\{0,1\}$ let $p^t\in\mathbb{R}^N_{++}$ and let $q^t\in\mathbb{R}^N_{++}$ maximize $f$ over $\{q\in\mathbb{R}^N_{++}: p^t\cdot q\le p^t\cdot q^t\}$.

**Theorem (Diewert 1976).** With shares $s_n^t=p_n^tq_n^t/p^t\cdot q^t$,

$$
\frac{f(q^1)}{f(q^0)}=\exp\Big(\sum_{n=1}^N\tfrac12\left(s_n^0+s_n^1\right)\ln\frac{q_n^1}{q_n^0}\Big)=Q_T .
$$

The dual statement holds for a homogeneous translog unit cost function and the Törnqvist price index.

**Proof idea.** For a quadratic $h(z)=a_0+a\cdot z+\frac12 z^\top Az$ with symmetric $A$, $h(z^1)-h(z^0)=\frac12(\nabla h(z^0)+\nabla h(z^1))\cdot(z^1-z^0)$. Apply it to $h=\ln f$ in $z=\ln q$. The interior first-order condition $\nabla f(q^t)=\mu_tp^t$ and Euler's identity $\nabla f(q^t)\cdot q^t=f(q^t)$ give $\partial\ln f/\partial\ln q_n=s_n^t$ at $q^t$.

## Depends on

- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Bilateral index number formulas](bilateral-index-formulas.md)

## Proof depends on

None.

## Sources

- [Diewert (1976), Exact and superlative index numbers, Journal of Econometrics 4, 115–145](https://doi.org/10.1016/0304-4076(76)90009-9)
