# Three types of normalized maxima

Write $z=(x-\mu)/\sigma$ with location $\mu\in\mathbb R$ and scale $\sigma>0$. The generalized extreme-value (GEV) distribution with shape $\xi\in\mathbb R$ has distribution function $G_\xi(z)$ at $x$, where

$$
G_\xi(z)=
\begin{cases}
\exp\!\left(-(1+\xi z)^{-1/\xi}\right), & \xi\ne0,\ 1+\xi z>0,\\
\exp(-e^{-z}), & \xi=0,\\
0, & \xi>0,\ z\le-1/\xi,\\
1, & \xi<0,\ z\ge-1/\xi.
\end{cases}
$$

In this convention $\xi=0$ is [Gumbel](../../continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md), $\xi>0$ is Fréchet (a heavy right tail), and $\xi<0$ is reverse-Weibull (a finite upper endpoint). “Reverse” distinguishes the maximum law from the usual Weibull waiting-time distribution.

## What the classification says

Start with IID observations with CDF $F$. **If** there are $a_n>0$ and $b_n\in\mathbb R$ such that the normalized maximum $(M_n-b_n)/a_n$ converges in distribution to a nondegenerate law, that limit is a GEV up to location and positive scale. Nondegenerate means not concentrated at one point. Such an $F$ is in that type's *maximum domain of attraction*. The theorem classifies limits **when they exist**; it does not turn $F^n$ into a GEV for each $n$.

One way to recognize the positive-shape case is through the [right tail](../../../infinite-divisibility-regular-variation/regular-variation/right-tail.md) $\bar F=1-F$. For an unbounded Pareto tail $\bar F(t)=t^{-\alpha}$ for $t\ge1$, $\alpha>0$, the ratio $\bar F(ct)/\bar F(t)$ tends to $c^{-\alpha}$ for every $c>0$. More generally, such [regular variation](../../../infinite-divisibility-regular-variation/regular-variation/ratio-tendsto.md) characterizes the Fréchet domain with $\xi=1/\alpha$. The index of the *tail* is negative; the GEV shape is positive.

## Worked capstone: center exponential maxima

Let $X_1,\ldots,X_n$ be independent, each with the rate-one exponential law. Its CDF is zero for $t<0$ and $1-e^{-t}$ for $t\ge0$. We want roughly one exceedance at the center, so solve $ne^{-b_n}=1$: this gives $b_n=\log n$. A further shift by $x$ multiplies the tail by $e^{-x}$ without any $n$-dependent factor, so take $a_n=1$.

Use the [exact maximum identity](iid-maximum.md) at $t=\log n+x$. For every integer $n\ge1$,

$$
\Pr(M_n-\log n\le x)=
\begin{cases}
0, & x<-\log n,\\
(1-e^{-x}/n)^n, & x\ge-\log n.
\end{cases}
$$

At the boundary the second branch gives zero. Below it, extending the power formula would give nonsense: at $n=2$ and $x=-\log 4$ it gives $1$, although the event is impossible. For each **fixed** real $x$, eventually $n>e^{-x}$. The second branch then applies, and $(1+t/n)^n\to e^t$ with $t=-e^{-x}$ gives the pointwise limit $\exp(-e^{-x})$. It is continuous, so this is [convergence in distribution](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md).

At $x=0$, the exact value for $n=2$ is $(1-1/2)^2=1/4$; the limiting value is $e^{-1}\approx0.367879$. Thus $1/4$ is exact; using the limit at $n=2$ overstates the probability by about $0.118$. For another occurrence of the limit, see [the slowest of independent first-passage times](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/slowest-first-passage-times/gumbel-type-limit-of-the-slowest-first-passage-times.md): the largest of unit-rate exponentials is its case $k=p=0$ and $A=\lambda=1$. The direct calculation here needs none of that result's machinery.

## Contrast: a bounded parent

For IID uniform observations on $[0,1]$, $M_n\le1$. Hence $M_n-\log n\le1-\log n\to-\infty$; its CDF tends to **one at every fixed real cutoff**, not to Gumbel. Instead measure distance from the endpoint in units of $1/n$: set $Z_n=n(M_n-1)$. For $-n\le x\le0$, $\Pr(Z_n\le x)=(1+x/n)^n$; it is zero for $x<-n$ and one for $x>0$. The limit is $e^x$ for $x\le0$ and one for $x>0$. This is the reverse-Weibull type with $\xi=-1$ (specifically $G_{-1}(x+1)$). It is the tail near the endpoint, not boundedness alone, that justifies this scaling.

## Depends on

- [Distribution functions](../properties-of-distribution-functions/distribution-function-properties.md)
- [Gumbel distribution function](../../continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)
- [Convergence in distribution](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md) for the meaning of a maximum domain of attraction.
- [Regularly varying functions](../../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md) for the Fréchet tail condition.

## Proof depends on

- [Finite-sample maximum law](iid-maximum.md) and [exponential CDF](../../continuous/measure-real-le-of-has-law-exp-measure.md) for the capstone derivation.

## Sources

- [QRM Tutorial, *Extreme value theory*](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=4), §§5.1.1–5.1.2, Definitions 5.1–5.2 and Theorems 5.3 and 5.7 (the family, classification and Fréchet domain).
- Richard A. Davis, [*Extreme Value Theory in Time Series Analysis*](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=4), Strasbourg (2008), slide 7, examples 1–2 (uniform and exponential normalizations), and slide 9, example 3 (the Pareto tail $t^{-\alpha}$).
