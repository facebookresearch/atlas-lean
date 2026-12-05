# A geometric sum of independent exponential variables

Let $0<p\le 1$ and $\mu>0$. Let $K$ have the [geometric law on the positive integers](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md) with success probability $p$: $P(K=k)=p(1-p)^{k-1}$ for $k\ge1$, with $K=1$ almost surely if $p=1$. Let $(B_i)_{i\ge1}$ be independent exponential random variables of rate $\mu$, and assume the entire sequence is independent of $K$. Then $\sum_{i=1}^K B_i$ has the exponential law of rate $p\mu$.

## Depends on

- [Geometric number of trials](../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md): the positive-integer convention for the geometric law.

## Proof depends on

- [Laplace transforms determine finite measures on the half-line](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): identify the law of the nonnegative sum from its transform.

## Proof

For $s\ge0$, the Laplace transform of each $B_i$ is $a=\mu/(\mu+s)$ by integrating its density. Conditioning on $K$, the transform of the sum is

$$
\sum_{k=1}^{\infty} p(1-p)^{k-1}a^k
=\frac{pa}{1-(1-p)a}=\frac{p\mu}{p\mu+s}.
$$

Here $(1-p)a<1$, including at $s=0$. This is the transform of an exponential variable of rate $p\mu$, and Laplace transforms determine the laws of nonnegative variables. For $p=1$ the sum is just $B_1$.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, §4.4, pp. 33–34, (4.10)–(4.13) and the transform derivation following (4.13), with $p=1-\rho$; $p=1$ is the one-term case.
