# Sample complexity of the matrix pencil method

This page asks how many samples suffice for the matrix pencil method to recover the rates and weights of a mixture of $k$ exponentials from empirical tail probabilities. It also asks how the error depends on the gap between the rates and on the smallest weight.

**Setting.** Let $T$ have the law $P(T>t)=\sum_{j=1}^k p_j e^{-\lambda_j t}$, with weights $p_j > 0$ summing to $1$ and rates $\lambda_1 > \dots > \lambda_k$ in $(0,1)$. Let $\Delta = \min_{i\ne j}|\lambda_i-\lambda_j|$ and $p_{\min} = \min_j p_j$. From $N$ independent samples of $T$, let $F_N(t)$ be the fraction of samples that are at most $t$ (the empirical CDF). The moments are the tail values $v_t = P(T \ge t)$ for $t = 0, 1, \dots, 2k-1$, and the empirical moments are $\tilde v_t = 1 - F_N(t)$. The *matrix pencil method* is a Prony-type procedure that recovers the $k$ rates and $k$ weights from the $2k$ values $v_0, \dots, v_{2k-1}$. Applied to $\tilde v_0, \dots, \tilde v_{2k-1}$, it outputs estimated rates $\tilde\lambda_j$ and estimated weights $\tilde p_j$ for $j = 1, \dots, k$. $O(\cdot)$ hides an absolute constant factor.

**Theorem.** For every $\delta > 0$ there is

$$N_0 = O\Big(\frac{k^{10}}{p_{\min}^4}\Big(\frac{2e}{\Delta}\Big)^{6k}\log\frac1\delta\Big)$$

such that, with probability $1-\delta$, the matrix pencil method applied to empirical moments $\tilde v_0, \dots, \tilde v_{2k-1}$ from $N \ge N_0$ samples outputs $(\tilde\lambda_j, \tilde p_j)_{j=1}^k$ with, for all $j$,

$$|\tilde\lambda_j - \lambda_j| = O\Big(\frac{k^{3.5}}{p_{\min}^2}\Big(\frac{2e}{\Delta}\Big)^{2k}\sqrt{\frac1N\log\frac1\delta}\Big), \qquad |\tilde p_j - p_j| = O\Big(\frac{k^{5}}{p_{\min}^2}\Big(\frac{2e}{\Delta}\Big)^{3k}\sqrt{\frac1N\log\frac1\delta}\Big).$$

Both errors decay as $N^{-1/2}$; accuracy $\epsilon$ for rates and weights requires, in addition to $N \ge N_0$, that $N$ be large enough that both bounds are at most $\epsilon$.

## Expansion

The upper bound uses Prony/matrix-pencil recovery from moments, whose conditioning is governed by inverse Vandermonde norms (Gautschi bounds), giving the matching $(1/\Delta)^{O(k)}$ dependence.

## Sources

- Younhun Kim, Frederic Koehler, Ankur Moitra, Elchanan Mossel and Govind Ramnarayan, "How Many Subpopulations Is Too Many? Exponential Lower Bounds for Inferring Population Histories", J. Comput. Biol. 27 (2020), 613–625, <https://doi.org/10.1089/cmb.2019.0318>; conference version in Research in Computational Molecular Biology (RECOMB 2019), Lecture Notes in Comput. Sci. 11467, Springer (2019), 136–157, <https://doi.org/10.1007/978-3-030-17083-7_9>; arXiv:1811.03177 (2018), <https://doi.org/10.48550/arXiv.1811.03177>: Theorem thm:matrix-pencil-sample-complexity (Section "Analysis of MPM under noise").
