# Robust covariance estimation under L4–L2 norm equivalence

Under $L_4$–$L_2$ norm equivalence alone, the three-stage covariance estimator of Mendelson and Zhivotovskiy achieves operator-norm error $c(L)\bigl(\|\Sigma\|_{\mathrm{op}}\sqrt{r(\Sigma)\log r(\Sigma)/N} + \frac{R_{\tilde{X}}}{\sqrt{N}}\sqrt{\log(1/\delta)}\bigr)$ once $N \ge c'(L)(r(\Sigma)\log r(\Sigma) + \log(1/\delta))$.

Let $d \ge 1$ and $N \ge 1$ be integers, and let $X_1, \dots, X_N$ be i.i.d. centered random vectors in $\mathbb{R}^d$ with unknown nonzero covariance matrix $\Sigma = \mathbb{E}[X_1 X_1^\top]$ and effective rank $r(\Sigma) = \operatorname{Tr}(\Sigma) / \|\Sigma\|_{\mathrm{op}} \ge 1$. Assume the **$L_4$–$L_2$ norm equivalence** condition with constant $L \ge 1$:

$$
\bigl(\mathbb{E}[\langle X_1, u \rangle^4]\bigr)^{1/4} \le L \bigl(\mathbb{E}[\langle X_1, u \rangle^2]\bigr)^{1/2} \qquad \text{for all } u \in \mathbb{R}^d.
$$

Set $\beta = (\operatorname{Tr}(\Sigma) \|\Sigma\|_{\mathrm{op}} N / \log r(\Sigma))^{1/4}$, define the truncated vector $\tilde{X} = X_1 \mathbf{1}\{\|X_1\|_2 \le \beta\}$, and define the weak variance $R_{\tilde{X}} = \sup_{u, v \in \mathbb{S}^{d-1}} \bigl(\mathbb{E}[\langle v, (\tilde{X} \tilde{X}^\top - \mathbb{E}[\tilde{X} \tilde{X}^\top]) u \rangle^2]\bigr)^{1/2}$ (Definitions 1.10–1.11). There exist constants $c(L), c'(L) > 0$ depending only on $L$ such that for every $\delta \in (0, 1)$, whenever $N \ge c'(L)(r(\Sigma) \log r(\Sigma) + \log(1/\delta))$, the three-stage estimator $\hat{\Sigma}_\delta$ satisfies, with probability at least $1 - \delta$,

$$
\|\hat{\Sigma}_\delta - \Sigma\|_{\mathrm{op}} \le c(L) \left(\|\Sigma\|_{\mathrm{op}} \sqrt{\frac{r(\Sigma) \log r(\Sigma)}{N}} + \frac{R_{\tilde{X}}}{\sqrt{N}} \sqrt{\log(1/\delta)}\right).
$$

## Depends on

- [Covariance matrix of a random vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Effective rank $r_k$](../../supervised-learning/effective-ranks-and-benign-overfitting/eff-rank.md)
- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)

## Proof depends on

- [Covariance matrix of a random vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Effective rank $r_k$](../../supervised-learning/effective-ranks-and-benign-overfitting/eff-rank.md)
- The general-norm mean estimation bound of Lugosi and Mendelson, as stated in Theorem 1.9 of the arXiv version of Mendelson and Zhivotovskiy, applied to truncated outer products.

## Expansion

A complete expansion structures the three-stage proof of Mendelson and Zhivotovskiy (2020):

1. **Trace and spectral-norm pre-estimation.** Use a median-of-means estimator $\hat{\phi}_1$ on $\|X_i\|_2^2$ to estimate $\operatorname{Tr}(\Sigma)$ within a factor of $2$, followed by a truncated empirical covariance on a second split at scale $\alpha \asymp \hat{\phi}_1$ to estimate $\|\Sigma\|_{\mathrm{op}}$ within a factor of $2$.
2. **Truncated quadratic process control.** Bound the bias and variance of the thresholded outer products $\tilde{X}_i \tilde{X}_i^\top$ using the $L_4$–$L_2$ norm equivalence and dimension-free matrix concentration indexed by $r(\Sigma)$.
3. **Boosting to arbitrary confidence $1 - \delta$.** Combine the calibrated truncation level with a median-of-means tournament over the operator-norm sphere to separate the $\sqrt{r(\Sigma)\log r(\Sigma)/N}$ term from the weak-variance confidence term $\frac{R_{\tilde{X}}}{\sqrt{N}}\sqrt{\log(1/\delta)}$.

## Sources

- S. Mendelson and N. Zhivotovskiy, *Robust covariance estimation under $L_4$–$L_2$ norm equivalence*, The Annals of Statistics 48(3) (2020), 1648–1664, Section 1 (arXiv:1809.10462v2, Definitions 1.10–1.11 and Theorem 1.12(2)). <https://doi.org/10.1214/19-AOS1862>
- S. Mendelson and N. Zhivotovskiy, *Robust covariance estimation under $L_4$–$L_2$ norm equivalence*, [arXiv:1809.10462v2](https://arxiv.org/abs/1809.10462v2) (2019), Theorem 1.9, p. 5, which the paper credits to Lugosi and Mendelson, and the start of §3, p. 13, for the general-norm estimate used in the proof of Lemma 2.2.
