# Guessing probability, min-entropy and collision probability

Let $X$ have probability mass function $p$ on a nonempty finite set $S$. A fixed guess $x$ succeeds with probability $p(x)$, so the best such guess succeeds with probability $\gamma(X)=\max_{x\in S}p(x)$. The **min-entropy** of $X$, in bits, is

$$
H_\infty(X)=-\log_2\gamma(X).
$$

## Related results

The [point-mass criterion](le-min-entropy-iff.md) says that, for every real $k$, $H_\infty(X)\ge k$ exactly when $p(x)\le 2^{-k}$ for every $x\in S$. For $X'$ drawn independently from the same law, the [collision probability](collision-probability.md) is $\Pr[X=X']$. It is the [sum of the squared masses](collision-probability-eq-sum-sq.md), and it is [at most the largest point mass](../../../InformationTheory/information-inequalities/hypothesis-testing-hashing-and-typicality/leftover-hash-lemma-collision-probability-of-the/collision-le-of-le.md).

## Expansion

Derived here, not stated by the cited sources: the maximum $\gamma(X)$ is positive because the masses sum to one, while individual outcomes may have mass zero. Since $\log_2$ is increasing, $-\log_2\gamma(X)$ is the minimum of $\log_2(1/p(x))$ over the outcomes of positive mass, the form in which the second source writes the min-entropy. Independence gives probability $p(x)^2$ to the event that both draws equal $x$; these events are disjoint, and their union is the event $X=X'$, which gives the sum of squares.

## Sources

- D. Boneh and V. Shoup, [*A Graduate Course in Applied Cryptography*, version 0.4](https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf), 2017, §8.10.4, p. 329 (guessing probability, immediately before Theorem 8.11).
- S. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), 2012, Definition 4.7, p. 85 (collision probability); Definitions 6.7 and 6.9, pp. 171 and 173 (base-two min-entropy and the point-mass criterion).
