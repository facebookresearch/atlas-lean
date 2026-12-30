# A ridge penalty makes the Poisson inversion of block counts stable

Let $A$ be a real $k \times n$ matrix with nonnegative entries, $b \in (0, \infty)^k$ and $\lambda > 0$. For counts $N \in [0, \infty)^k$ and $x \in [0, \infty)^n$ let

$$
\Phi_N(x) = \sum_{i=1}^k \bigl( (Ax + b)_i - N_i \log (Ax + b)_i \bigr) + \frac{\lambda}{2} |x|^2 ,
$$

the negative log-likelihood of independent Poisson counts with the means $(Ax + b)_i$, up to a constant, with a ridge penalty. Then $\Phi_N$ has exactly one minimizer $\hat{x}(N)$ on $[0, \infty)^n$, and

$$
|\hat{x}(N) - \hat{x}(N')| \le \frac{\|A\|}{\lambda \min_i b_i}\, |N - N'| \qquad (N, N' \in [0, \infty)^k) ,
$$

with Euclidean norms and the operator norm of $A$.

In the model of [Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md), $x$ contains the weights of the law $\mu$ on $n$ given ancestry times, $Ax$ the expected numbers of detected true blocks in the
length bins, and $b_i$ the expected number of false reports in the bin $B_i$, if it is positive.

## Depends on

- [Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md)

## Proof depends on

None.

## Expansion

A good expansion treats a penalty $|Dx|^2$ on differences of neighbouring weights together with a small ridge term, and the bias of the estimator for $\lambda \to 0$.

## Sources

- The result is derived here.
