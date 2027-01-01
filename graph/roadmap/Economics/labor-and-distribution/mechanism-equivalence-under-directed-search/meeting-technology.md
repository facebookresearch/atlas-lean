# Meeting technology under directed search

Let $\lambda>0$ be the ratio of buyers to sellers. A meeting technology gives two probability distributions on the nonnegative integers at each such ratio. The functions $P_n,Q_n$ are real-valued functions of a real variable, with no restrictions at nonpositive ratios.

- $P_n(\lambda)$ is the probability that a seller meets exactly $n$ buyers.
- For $n\ge 1$, $Q_n(\lambda)$ is the probability that a buyer meets a seller in a group of $n$ buyers, counting that buyer. The probability of meeting no seller is $Q_0(\lambda)=1-\sum_{n\ge 1}Q_n(\lambda)$.

Both sequences are nonnegative and each sums to one. Counting the buyers in meetings of size $n$ from either side gives the consistency requirement

$$n P_n(\lambda)=\lambda Q_n(\lambda)\qquad(n\ge 1).$$

On $(0,\infty)$ each $P_n$ is twice differentiable and $P_0$ is strictly convex. For every $\lambda>0$ we require $0<P_0(\lambda)<1$ and the following first-order stochastic dominance conditions:

$$P_0'(\lambda)<0,\qquad \sum_{n=0}^N P_n'(\lambda)\le 0\quad(N=0,1,2,\ldots).$$

These derivative conditions concern the seller's distribution only. The definition imposes no separate dominance condition on the buyer's distribution.

## Sources

- Definition introduced here for the positive-ratio model. Background: J. Eeckhout and P. Kircher, [*Sorting versus screening: Search frictions and competing mechanisms*](https://doi.org/10.1016/j.jet.2010.01.005), Journal of Economic Theory 145(4), 1354–1385 (2010), §2.1, (1)–(3) (not read; unverified).
