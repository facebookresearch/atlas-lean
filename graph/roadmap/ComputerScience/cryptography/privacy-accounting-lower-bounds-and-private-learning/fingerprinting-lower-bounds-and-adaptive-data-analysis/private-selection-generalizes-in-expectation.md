# Differentially private selection of a statistic generalizes in expectation

Let $P$ be a probability distribution on a measurable space $\mathcal{Z}$, let $n$ be a positive integer, and sample $S=(z_1,\ldots,z_n)$ by drawing its entries independently with law $P$. Give the dataset space the product σ-algebra. Let $Q$ be a measurable space of queries, each $q \in Q$ giving a function $\varphi_q : \mathcal{Z} \to [0,1]$, with $(q, z) \mapsto \varphi_q(z)$ jointly measurable. Let $M$ be an algorithm that, given $S$, outputs a random query $q_S \in Q$ (a Markov kernel from data sets to $Q$), and that is $(\varepsilon,\delta)$-[differentially private](../../differential-privacy/differentially-private.md) for data sets differing in [at most one entry](../../differential-privacy/hamming-adj.md), with $\varepsilon\ge0$ real and $0\le\delta<\infty$. Write $\mathbb E_{S,M}$ for expectation over the joint draw of $S$ and the query from $M(S)$. Then

$$
\Big| \mathbb{E}_{S, M}\Big[\frac1n\sum_{i=1}^n \varphi_{q_S}(z_i)\Big] - \mathbb{E}_{S, M}\big[\mathbb{E}_{z \sim P}[\varphi_{q_S}(z)]\big] \Big| \le e^{\varepsilon} - 1 + \delta.
$$

The inequality bounds the absolute difference of the two expectations. It does not bound the expected absolute error of a selected query or give a high-probability guarantee.

## Sources

- C. Dwork, V. Feldman, M. Hardt, T. Pitassi, O. Reingold, A. Roth, "Preserving Statistical Validity in Adaptive Data Analysis", STOC (2015), [arXiv:1411.2664v3](https://arxiv.org/abs/1411.2664v3), §2.1, Corollary 7 (the bound over a discrete data universe).
- R. Bassily, K. Nissim, A. Smith, T. Steinke, U. Stemmer, J. Ullman, "Algorithmic Stability for Adaptive Data Analysis", STOC (2016), [arXiv:1511.02513v1](https://arxiv.org/abs/1511.02513v1), §3.1, Lemma 3.1 (a one-sided estimate in the finite-universe setting). The statement above uses a measurable data space and a measurable family of query evaluations.
