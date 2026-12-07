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

## Which maxima can approach these types?

The [maximum domain of attraction](maxima-attraction.md) specifies what it means for normalized IID maxima to approach a given CDF. The extremal-types theorem classifies a **nondegenerate limit if it exists**, up to location and positive scale. It does not claim that $F^n$ is GEV for finite $n$. Reading the classification is enough here; the examples below have direct derivations.

For comparison, when $\bar F=1-F$ is positive for all large arguments and [regularly varying](../../../infinite-divisibility-regular-variation/regular-variation/ratio-tendsto.md) with index $-\alpha<0$, the parent is in the Fréchet domain with $\xi=1/\alpha$. A Pareto tail $t^{-\alpha}$ for $t\ge1$ gives the ratio $c^{-\alpha}$ for every $c>0$ and all sufficiently large $t$. The index of the tail and the GEV shape have opposite signs.

## Two concrete normalizations

For the worked derivation start with the [exponential maximum](maxima-exponential-cdf.md); for the bounded contrast read the [uniform endpoint limit](maxima-uniform-limit.md). Their different centers and scales are properties of their parent tails, not of the definition of $G_\xi$.

## Depends on

- [Distribution functions](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)
- [Standard Gumbel CDF](../../continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)

## Proof depends on

None.

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.1.1, Definition 5.2 and Theorem 5.3; §5.1.2, Theorem 5.7](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=5)
- [Richard A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), slide 9 (Pareto example)](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=5)
