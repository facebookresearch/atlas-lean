# Minimax lower bound for estimating weights

This page asks how accurately the weights of a mixture of exponentials can be estimated from $N$ samples. The rates of the mixture are fixed, known and separated by a gap $\Delta$.

**Setting.** A mixture of $k$ exponentials with rates $\lambda_1, \dots, \lambda_k$ and weight vector $p = (p_1, \dots, p_k)$ is the law with CDF $F(t) = 1 - \sum_{j=1}^k p_j e^{-\lambda_j t}$. The rates are *$\Delta$-separated* when any two of them differ by at least $\Delta$. An estimator $\hat p$ is any function of $N$ independent samples that returns a weight vector. $\mathbb{E}$ is the expectation when the $N$ samples are drawn from the mixture with weights $p$, the maximum is over weight vectors $p$, and the infimum is over all estimators $\hat p$. The $\ell_1$ norm of a vector $x$ is $\|x\|_1 = \sum_j |x_j|$, so the $\ell_1$ error of an estimate $\hat p$ is $\|p - \hat p\|_1 = \sum_j |p_j - \hat p_j|$. The *minimax $\ell_1$ error for the weights* is $\inf_{\hat p}\max_p \mathbb{E}\|p - \hat p\|_1$, the smallest worst-case expected $\ell_1$ error that any estimator can achieve.

**Theorem.** Let $k$ be the number of components; for integers $m>k>3$ and $\Delta=1/(m+k-1)$ there exist $\Delta$-separated rates $\lambda_1,\dots,\lambda_k$, held fixed and known, for which the minimax $\ell_1$ error for the weights satisfies

$$\inf_{\hat p}\max_p \mathbb{E}\|p - \hat p\|_1 \ge \frac14\min\Big(1, \frac{k-3}{\sqrt{2N}}\Big(\frac{1}{\Delta(k-3)}\Big)^{k-4}\Big).$$

## Expansion

Two mixtures with well-separated rates can match on their first moments, with the residual difference shrinking like $\Delta^{k}$ (a Turán-type construction); Le Cam's two-point method then gives the lower bound.

## Sources

- Younhun Kim, Frederic Koehler, Ankur Moitra, Elchanan Mossel and Govind Ramnarayan, "How Many Subpopulations Is Too Many? Exponential Lower Bounds for Inferring Population Histories", J. Comput. Biol. 27 (2020), 613–625, <https://doi.org/10.1089/cmb.2019.0318>; conference version in Research in Computational Molecular Biology (RECOMB 2019), Lecture Notes in Comput. Sci. 11467, Springer (2019), 136–157, <https://doi.org/10.1007/978-3-030-17083-7_9>; arXiv:1811.03177 (2018), <https://doi.org/10.48550/arXiv.1811.03177>: Theorem thm:minimax-lower-bound (appendix with the information-theoretic lower bounds).
