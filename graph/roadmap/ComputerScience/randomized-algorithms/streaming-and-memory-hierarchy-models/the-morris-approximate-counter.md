# The Morris approximate counter

The *Morris counter* approximately counts the number $n$ of tokens in a stream. It keeps one register $x \in \mathbb{N}$, initially $0$. On each token it draws a fresh Bernoulli coin: with probability $2^{-x}$ it increments $x$ to $x + 1$, and otherwise it leaves $x$ unchanged. Its estimate of $n$ is $\hat n = 2^x - 1$. After $n$ tokens the register has some law on $\{0, 1, \dots, n\}$, since it takes at most one unit step per token.

**Theorem.** For every $n \ge 0$, the doubling observable $C_n = 2^x$ after $n$ tokens has expectation

$$
\mathbb{E}[C_n] = n + 1 .
$$

## Remarks

The source's claims beyond the statement above. Chakrabarti writes: "We shall prove that ECn = n + 1, which shows that n̂ is an unbiased estimator for n." (Section 4.3), which is [the unbiasedness of $2^x - 1$](integral-estimate.md); "Lemma 4.3.1. For all n ≥ 0, ECn = n + 1 and VarCn = n(n − 1)/2.", whose [variance part](variance-value.md) has its own page; and, combining independent copies by the median of means, "Theorem 4.4.2. For a stream of length at most m, the problem of approximately counting the number of tokens admits an (ε, δ)-estimation in O(log log m · ε^{−2} log δ^{−1}) space.", whose proof aborts a copy once its register exceeds $2 \log m$ at the cost of an extra $o(1)$ failure probability. A [median-of-means bound](median-failure.md) and its [register space](register-array-card-le.md) have their own pages; they cap each register at a level that depends on the number of copies instead of aborting it.

## Sources

- A. Chakrabarti, *Data Stream Algorithms*, lecture notes, Dartmouth College (update of 1 July 2025), <https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>, Unit 4: Algorithm 5 (the Morris counter), Algorithm 6 (the equivalent doubling formulation), Section 4.3 and Lemma 4.3.1 ($\mathbb{E} C_n = n + 1$ and $\operatorname{Var} C_n = n(n - 1)/2$, with proof), Lemma 4.4.1 (median of means), and Theorem 4.4.2 (an $(\varepsilon, \delta)$-estimation in $O(\log\log m \cdot \varepsilon^{-2}\log\delta^{-1})$ space).
