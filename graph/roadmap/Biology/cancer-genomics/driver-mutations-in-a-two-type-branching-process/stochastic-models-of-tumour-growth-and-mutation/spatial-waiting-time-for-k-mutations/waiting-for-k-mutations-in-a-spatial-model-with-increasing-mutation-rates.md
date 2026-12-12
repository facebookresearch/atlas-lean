# Waiting time for `k` mutations under slow mutation

**Model.** Cells occupy the $d$-dimensional torus $[0,L]^d$ of volume $N=L^d$, where $d\ge1$.
Initially every point has type $0$. For each $i\ge1$, the type-$i$ mutation events form a Poisson
process in space-time of intensity $\mu_{N,i}>0$ on the torus, independently for different $i$.
An event at a point of type $i-1$ gives it type $i$. Each mutation spreads deterministically as a
ball with speed $\alpha_N>0$, replacing points of lower type. Let $\sigma_k$ be the first time at
which some point has type $k$.

Assume that the mutation rates are asymptotically increasing in the sense of Eq. (2) of the source:

$$
\mu_{N,1}\lesssim\mu_{N,2}\lesssim\mu_{N,3}\lesssim\cdots,
$$

so $\mu_{N,i}/\mu_{N,i+1}$ remains bounded as $N\to\infty$ for every $i\ge1$.

**Theorem (slow-mutation regime).** Fix $k\in\mathbb N$. Suppose

$$
\mu_{N,1}\ll\frac{\alpha_N}{N^{(d+1)/d}},
$$

that is, $\mu_{N,1}N^{(d+1)/d}/\alpha_N\to0$, and, for $1\le i\le k$,

$$
\frac{\mu_{N,i}}{\mu_{N,1}}\longrightarrow c_i\in(0,\infty].
$$

Let $W_1,\ldots,W_k$ be independent random variables such that $W_i$ is exponential with rate
$c_i$ when $c_i<\infty$, and $W_i=0$ when $c_i=\infty$. Then

$$
N\mu_{N,1}\sigma_k\ \Longrightarrow\ W_1+\cdots+W_k
$$

in distribution as $N\to\infty$.

## Remarks

The other mutation-rate regimes and distance limits are stated on the pages
[Fast later mutations](../../tendsto-in-distribution-waiting-time-fas.md),
[Nucleation regime](../../tendsto-waiting-time-nucleation.md),
[Mixed regime](../../tendsto-waiting-time-mixed.md),
[Distance under fast later mutations](../../tendsto-first-mutation-distance-fast.md), and
[Distance in the mixed regime](../../tendsto-first-mutation-distance-mixed.md).

## Sources

- Brian Chao and Jason Schweinsberg, "A spatial mutation model with increasing mutation rates",
  *Journal of Applied Probability* 60(4) (2023), 1157–1180,
  <https://doi.org/10.1017/jpr.2022.120>; numbering as in arXiv:2108.09590v1: Section 2, Eq. (2)
  and Theorem 1.
