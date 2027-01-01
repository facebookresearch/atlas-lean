# The Morris approximate counter

The *Morris counter* approximately counts the number $n$ of tokens in a stream. It keeps one register $x \in \mathbb{N}$, initially $0$. On each token it draws a fresh Bernoulli coin: with probability $2^{-x}$ it increments $x$ to $x + 1$, and otherwise it leaves $x$ unchanged. Its estimate of $n$ is $\hat n = 2^x - 1$. After $n$ tokens the register has some law on $\{0, 1, \dots, n\}$, since it takes at most one unit step per token.

**Theorem.** For every $n \ge 0$, the doubling observable $C_n = 2^x$ after $n$ tokens has expectation

$$
\mathbb{E}[C_n] = n + 1 .
$$

## Remarks

Chakrabarti deduces from this mean that $2^x - 1$ is an [unbiased estimator of $n$](integral-estimate.md) (Section 4.3), and gives the [variance of $C_n$](variance-value.md) in the same lemma (Lemma 4.3.1). Section 4.4 amplifies the basic estimator by a [median of means](median-failure.md) and limits the size of the stored register, which leads to the space bound of Theorem 4.4.2; the [register space](register-array-card-le.md) has its own page.

## Sources

- A. Chakrabarti, *Data Stream Algorithms*, lecture notes, Dartmouth College (update of 1 July 2025), <https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>, Unit 4: Algorithm 5 (the Morris counter), Algorithm 6 (the equivalent doubling formulation), Section 4.3 and Lemma 4.3.1 ($\mathbb{E} C_n = n + 1$ and $\operatorname{Var} C_n = n(n - 1)/2$, with proof), Lemma 4.4.1 (median of means), and Theorem 4.4.2 (an $(\varepsilon, \delta)$-estimation in $O(\log\log m \cdot \varepsilon^{-2}\log\delta^{-1})$ space).
