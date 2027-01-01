# Chakrabarti–Cormode–McGregor: near-optimal streaming estimation of entropy

Chakrabarti, Cormode and McGregor gave a one-pass streaming algorithm that approximates the empirical entropy of a stream of length $m$ to within a factor $1 \pm \varepsilon$ in $O(\varepsilon^{-2}\log(1/\delta)\log m\,(\log m + \log n))$ bits, and proved an $\Omega(\varepsilon^{-2}/\log^2(1/\varepsilon))$ lower bound.

**Theorem (Chakrabarti, Cormode and McGregor, 2010).** Let $A = \langle a_1, \dots, a_m \rangle$ be an insertion-only stream of length $m \ge 1$ with tokens $a_j \in [n]$, let $m_i = |\{j : a_j = i\}|$ and $p_i = m_i/m$, and let $H(p) = -\sum_{i} p_i \lg p_i$ be its empirical entropy, with $\lg = \log_2$ and $0 \lg 0 = 0$ ($m = 0$ is excluded, since then $p$ is undefined). An algorithm $(\varepsilon, \delta)$-approximates $H$ if it outputs $\hat H$ with $|\hat H - H(p)| \le \varepsilon H(p)$ with probability at least $1 - \delta$. (a) (Theorem 2.5.) For all $\varepsilon, \delta \in (0, 1)$ there is a one-pass randomized algorithm that $(\varepsilon, \delta)$-approximates $H(p)$ using $O\bigl(\varepsilon^{-2} \log(2/\delta)\, \log(2m)\, \log(2mn)\bigr)$ bits of space (the source writes $O(\varepsilon^{-2}\log(\delta^{-1})\log m(\log m + \log n))$; the constants $2$ only prevent the logarithms from vanishing at $m = 1$ or $\delta$ near $1$). When all tokens are equal, $H(p) = 0$ and the algorithm outputs exactly $0$. (b) (Theorem 3.5.) There are constants $c, \varepsilon_0 \gt 0$ such that for every $\varepsilon \in (0, \varepsilon_0]$, every one-pass randomized algorithm that $(\varepsilon, 1/4)$-approximates $H(p)$ on all streams uses at least $c\, \varepsilon^{-2} / \log^2(1/\varepsilon)$ bits on some stream, already for streams whose length and universe size are polynomial in $1/\varepsilon$.

## Expansion

If every token agrees, return entropy zero; the nonzero-entropy analysis below concerns streams with at least two distinct tokens. Basic estimator: for a function $f$ with $f(0) = 0$, pick $J \in [m]$ uniformly and let $R = |\{j : a_j = a_J,\ J \le j \le m\}|$ be the number of occurrences of the sampled token at or after the sampled position (so $R \ge 1$). Then $X = f(R) - f(R - 1)$ satisfies $\mathbb{E}[X] = \frac{1}{m}\sum_i \sum_{r=1}^{m_i} (f(r) - f(r-1)) = \frac{1}{m}\sum_i f(m_i)$ by telescoping. With $\lambda_m(x) = x \lg(m/x)$, $\lambda_m(0) = 0$, this gives $\mathbb{E}[X] = H(p)$; for the stream $\langle a, b \rangle$ each sample has $R = 1$ and $X = \lambda_2(1) = 1 = H(p)$. On $1 \le x \le m$, $-\lg e \le \lambda_m(x) - \lambda_m(x - 1) \le \lg m$, so by a Chernoff–Hoeffding bound (Lemma 2.2 of the source) the average of $c = O(\varepsilon^{-2} \log(1/\delta) \log m)$ independent copies is an $(\varepsilon, \delta)$-approximation provided $\mathbb{E}[X]$ is bounded below by a constant. This holds when the largest empirical probability $p_{\max}$ is at most $2/3$, since then $H(p) \gt 0.9$. When one token is a strong majority, the algorithm uses a backup sample: it keeps, with random labels, the token with the smallest label and the smallest-labelled token different from it, each with its count since it was picked, which yields a sample $R'$ from the stream with the majority token removed, and it estimates $p_{\max}$ with the Misra–Gries algorithm. If the estimate $\hat p_{\max}$ exceeds $1/2$, the output is $(1 - \hat p_{\max})\,\overline{X'} + \hat p_{\max} \lg(1/\hat p_{\max})$, where $\overline{X'}$ averages the copies of $\lambda_m(R') - \lambda_m(R' - 1)$; otherwise it is the plain average. The lower bound reduces the one-way Gap-Hamming problem on $N$-bit strings, with $\varepsilon^{-1} = 3\sqrt{N}(\lg N + 1/2)$, to entropy estimation on a stream of $2N$ tokens over $[N] \times \{0, 1\}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Streaming algorithms, empirical entropy with base-$2$ logarithms, and multiplicative $(\varepsilon, \delta)$-approximation.
- The sampling estimator with $R$ counting occurrences at or after the sampled position, its telescoping expectation, and the Chernoff–Hoeffding bound for bounded summands.
- The Misra–Gries frequency estimates and the backup-sample technique for removing a majority token.
- The one-way communication lower bound for Gap-Hamming distance and the reduction to entropy estimation.

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)
- [Shannon entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)
- [Shannon entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [The Misra–Gries frequency estimates](../../streaming-and-memory-hierarchy-models/the-misra-gries-frequency-estimates.md)
- [Chakrabarti–Regev lower bound for Gap-Hamming Distance](../../../../../TheoryOfComputation/communication-complexity/streaming-sketching-and-sublinear-complexity/the-chakrabarti-regev-lower-bound-for-gap-hamming-distance.md)

## Sources

- A. Chakrabarti, G. Cormode and A. McGregor, “A near-optimal algorithm for estimating the entropy of a stream”, *ACM Transactions on Algorithms* 6(3) (2010), 1–21, [doi:10.1145/1798596.1798604](https://doi.org/10.1145/1798596.1798604) (Definition 2.1 and Lemma 2.2: the estimator; Theorem 2.5: the upper bound; Theorem 3.5: the lower bound).
