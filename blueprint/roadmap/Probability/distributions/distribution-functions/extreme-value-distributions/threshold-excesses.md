# Block maxima or threshold excesses?

Let $X$ have real CDF $F$. At any threshold $u$ with $F(u)<1$, the **excess** is $X-u$ conditional on $X>u$. Its CDF is zero for $y<0$ and, for $y\ge0$, is exactly

$$
F_u(y)=\Pr(X-u\le y\mid X>u)=\frac{F(u+y)-F(u)}{1-F(u)}.
$$

The generalized Pareto distribution (GPD) used to approximate this law has scale $\beta>0$ and shape $\xi$. For $y\ge0$ in the range $1+\xi y/\beta>0$, its CDF is

$$
H_{\xi,\beta}(y)=
\begin{cases}
1-(1+\xi y/\beta)^{-1/\xi}, & \xi\ne 0,\\
1-\exp(-y/\beta), & \xi=0.
\end{cases}
$$

It is zero below zero; for $\xi<0$ it equals one at and above $-\beta/\xi$. The conditional CDF is an identity; matching it to a GPD at a chosen threshold is not.

## One record, two sampling rules

Suppose two blocks of equal length contain $(2,8,9)$ and $(1,4,5)$. Block maxima retain **9 and 5**: one observation per block, including the second. With threshold $u=6$, the exceeding observations are 8 and 9; the excesses are **2 and 3**. Neither comes from the second block. A histogram of those two excesses cannot tell us how often $X>6$ without the original observation count.

Why do the models share a shape but not a CDF? Under IID sampling, suppose $F$ belongs to the [maximum domain of attraction](gev-types.md) of a GEV with shape $\xi$ and write $x_F=\sup\{t:F(t)<1\}$, possibly $+\infty$. As $u$ approaches $x_F$ from below there is a threshold-dependent scale $\beta(u)>0$ for which the GPD approximates $F_u$: the supremum of the absolute CDF error over $0\le y<x_F-u$ tends to zero. Large blocks motivate a GEV for **one maximum**; high thresholds motivate a GPD for **an amount above the threshold, given it was crossed**. Neither limit selects a good finite block size or threshold for a particular record.

Under the rate-one exponential model the distinction is visible without fitting anything. For $u,y\ge0$, the exact conditional tail is $e^{-(u+y)}/e^{-u}=e^{-y}$: the excess has the GPD with $\xi=0$ and $\beta=1$ at **every** such threshold. In contrast, the maximum of two observations has CDF $1/4$ at $\log 2$, not the Gumbel approximation $e^{-1}$.

## What a return level assumes

Fix a block length and assume independent observations from an unchanging common distribution, nonoverlapping blocks, and a tail in the proposed domain of attraction. Assume also that the block size (or threshold) makes the approximation credible at the probability of interest. For a continuous, strictly increasing block CDF $B$ on its interior and $T>1$, the $T$-block return level is $r_T=B^{-1}(1-1/T)$: each block exceeds it with probability $1/T$. For independent blocks the probability of at least one exceedance in $k$ blocks is $1-(1-1/T)^k$, not a promise of one exceedance every $T$ blocks. For example, with $T=k=10$ it is about $0.6513$.

For a Gumbel block model use its [quantile](../../continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-quantile.md) at $1-1/T$. For a threshold model, first restore the crossing probability $p_u=1-F(u)$: $\Pr(X>u+y)=p_u[1-F_u(y)]$. Replacing $F_u$ by a fitted GPD and then using the [maximum law](iid-maximum.md) for a block of $n$ observations are two separate steps. Clustering breaks the IID product; changing conditions can change $p_u$ or the tail itself. A fitted return level is therefore a model-dependent extrapolation, not a property certified by the observed maxima or excesses.

## Depends on

- [Distribution functions](../properties-of-distribution-functions/distribution-function-properties.md)
- [GEV shape convention](gev-types.md)

## Proof depends on

- [Exact distribution of a block maximum](iid-maximum.md) for the block calculation.
- [Exponential CDF](../../continuous/measure-real-le-of-has-law-exp-measure.md) for the memoryless example.

## Sources

- [QRM Tutorial, *Extreme value theory*](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=21), §5.2, Definitions 5.12–5.13, Example 5.14 and Theorem 5.15 (support, excess CDF, exact cases and domain-of-attraction hypothesis).
- [QRM Tutorial, §5.1.4](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=17), Remark 5.10 and “Return levels and return periods” (block-size tradeoff and the block quantile).
