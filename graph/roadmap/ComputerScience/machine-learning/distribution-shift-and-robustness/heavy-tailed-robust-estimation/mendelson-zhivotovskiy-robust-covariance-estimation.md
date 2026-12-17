# Robust covariance estimation under L4–L2 norm equivalence

For effective rank $r(\Sigma)\ge e$, under $L_4$–$L_2$ norm equivalence, the three-stage covariance estimator of Mendelson and Zhivotovskiy achieves operator-norm error $c(L)\bigl(\|\Sigma\|_{\mathrm{op}}\sqrt{r(\Sigma)\log r(\Sigma)/N} + \frac{R_{\tilde{X}}}{\sqrt{N}}\sqrt{\log(1/\delta)}\bigr)$ once $N \ge c'(L)(r(\Sigma)\log r(\Sigma) + \log(1/\delta))$.

Let $d \ge 1$ and $N \ge 1$ be integers, and let $X_1, \dots, X_N$ be i.i.d. centered random vectors in $\mathbb{R}^d$ with unknown nonzero covariance matrix $\Sigma = \mathbb{E}[X_1 X_1^\top]$ and effective rank $r(\Sigma) = \operatorname{Tr}(\Sigma) / \|\Sigma\|_{\mathrm{op}} \ge e$, so that $\log r(\Sigma) \ge 1$. Smaller effective ranks are not covered: $\log r(\Sigma)$ is $0$ at $r(\Sigma) = 1$ and tends to $0$ as $r(\Sigma)$ decreases to $1$, so the sample condition below could hold for $N = 1$, which leaves nothing for the second and third of the three independent splits. Assume the **$L_4$–$L_2$ norm equivalence** condition with constant $L \ge 1$:

$$
\bigl(\mathbb{E}[\langle X_1, u \rangle^4]\bigr)^{1/4} \le L \bigl(\mathbb{E}[\langle X_1, u \rangle^2]\bigr)^{1/2} \qquad \text{for all } u \in \mathbb{R}^d.
$$

Set $\beta = (\operatorname{Tr}(\Sigma) \|\Sigma\|_{\mathrm{op}} N / \log r(\Sigma))^{1/4}$, define the truncated vector $\tilde{X} = X_1 \mathbf{1}\{\|X_1\|_2 \le \beta\}$, and define the weak variance $R_{\tilde{X}} = \sup_{u, v \in \mathbb{S}^{d-1}} \bigl(\mathbb{E}[\langle v, (\tilde{X} \tilde{X}^\top - \mathbb{E}[\tilde{X} \tilde{X}^\top]) u \rangle^2]\bigr)^{1/2}$ (Definitions 1.10–1.11). There exist constants $c(L) > 0$ and $c'(L) \ge 2$ depending only on $L$, with $c'(L)$ large enough that the condition below gives a nonempty block for each split, such that for every $\delta \in (0, 1)$, whenever $N \ge c'(L)(r(\Sigma) \log r(\Sigma) + \log(1/\delta))$, the three-stage estimator $\hat{\Sigma}_\delta$ satisfies, with probability at least $1 - \delta$,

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
- [Factor-two covariance trace estimation by median of means](covariance-trace-median-of-means.md)
- [Operator-norm bias of radially truncated outer products](covariance-truncation-operator-bias.md)
- [Trace loss from radial truncation](covariance-truncation-trace-loss.md)
- [Weak variance bound for truncated outer products](truncated-outer-product-weak-variance.md)

## Expansion

1. **Spectral-norm pilot.** The median-of-means trace pilot gives the factor-two trace estimate. On the independent second split, establish the factor-two spectral-norm estimate in Section 2, Stage 2, equation (20), by combining truncation bias with the stochastic bound for the block estimator in (18). The source uses a cutoff on the Euclidean norm proportional to the square root of the trace pilot and takes the norm of the resulting block estimate, rather than the norm of a plain empirical covariance.
2. **Truncated quadratic process.** The population operator-norm bias, trace loss, and directional weak variance are bounded. For the stochastic term, establish the bounds on the norm and trace of the matrix second moment $B=\mathbb E[(ZZ^\top)^2]$, with $Z$ the truncated vector, and the comparison of its effective rank with $r(\Sigma)$. Apply the intrinsic-dimension matrix Bernstein bound to control the expected operator norm of the centered empirical process, and justify the Gaussian comparison used in Lemma 2.2(2).
3. **Confidence boosting.** State the matrix block estimator (18) and the general-norm mean-estimation guarantee it uses. Show that the two pilot estimates calibrate the final cutoff on the independent third split, combine the stochastic estimate with the operator-norm bias, and allocate failure probabilities across the three stages. This must preserve the separation between the effective-rank term and the weak-variance confidence term. Effective ranks below $e$ are outside the statement: a version for them would need the floored logarithm $\max\{1,\log r(\Sigma)\}$ in the cutoff, the rate and the sample condition alike.

## Sources

- S. Mendelson and N. Zhivotovskiy, *Robust covariance estimation under $L_4$–$L_2$ norm equivalence*, The Annals of Statistics 48(3) (2020), 1648–1664, Section 1 (arXiv:1809.10462v2, Definitions 1.10–1.11 and Theorem 1.12(2)). <https://doi.org/10.1214/19-AOS1862>
- S. Mendelson and N. Zhivotovskiy, *Robust covariance estimation under $L_4$–$L_2$ norm equivalence*, [arXiv:1809.10462v2](https://arxiv.org/abs/1809.10462v2) (2019), Theorem 1.9, p. 5, which the paper credits to Lugosi and Mendelson, and the start of §3, p. 13, for the general-norm estimate used in the proof of Lemma 2.2.
