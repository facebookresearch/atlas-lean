# Benign overfitting of minimum-norm interpolation in linear regression

This node collects the benign-overfitting theorem of Bartlett, Long, Lugosi and Tsigler for the minimum-norm
interpolant in linear regression.

## Expansion

1. **Model and risk.** The regression model and the existing ridgeless-estimator definition give the setup. The Hilbert-space specialization still needs the almost-sure full-row-rank argument and the formula $\hat\theta=X^{\mathsf T}(XX^{\mathsf T})^{-1}\mathbf y$, where $(X\theta)_i=\langle x_i,\theta\rangle$, $\mathbf y=(y_i)_{i=1}^n$, and $X^{\mathsf T}$ denotes the adjoint. The excess-risk definition is a separate item: $R(\hat\theta)$ is the expected difference between the squared losses of $\hat\theta$ and $\theta^*$ on an independent test pair, conditional on the training sample.
2. **Effective ranks.** The linked definitions give $r_k$, $R_k$, and the first qualifying index $k^*$, including the empty-set convention. The linked minimization identity evaluates the objective that occurs in the noise-trace bounds; it does not establish those bounds.
3. **Finite-sample bounds.** Separate proof steps are the reduction from risk to signal and noise (Lemma 7), the upper and lower noise-trace estimates (Lemmas 11 and 16), the signal upper bound (Appendix J), and the Gaussian worst-case lower bound (Appendix K). Theorem 4 requires constants $b,c,c_1>1$ depending only on $\sigma_x$. For $0<\delta\le1/2$ with $\log(1/\delta)<n/c$, the large-cutoff branch $k^*\ge n/c_1$, including $k^*=+\infty$, gives $\mathbb E R(\hat\theta)\ge\sigma^2/c$. In the other branch the expected lower bound is $(\sigma^2/c)(k^*/n+n/R_{k^*}(\Sigma))$, and the upper bound with probability at least $1-\delta$ is

$$
c\|\theta^*\|^2\|\Sigma\|\max\left\{\sqrt{r_0(\Sigma)/n},\ r_0(\Sigma)/n,\ \sqrt{\log(1/\delta)/n}\right\}+c\log(1/\delta)\sigma_y^2\left(k^*/n+n/R_{k^*}(\Sigma)\right).
$$

The separate Gaussian claim has universal positive constants $a_1,a_2$ and a positive integer $n_0$: for every $n\ge n_0$, covariance $\Sigma$ for which $r_0$ is defined and the covariates below satisfy the sample-rank condition of the [regression model](hilbert-linear-regression-model.md) (for Gaussian covariates, $\Sigma$ has rank at least $n+1$), and $t\ge0$, some $\theta^*$ of norm $t$ gives, under $x\sim N(0,\Sigma)$ and $y\mid x\sim N(\langle x,\theta^*\rangle,t^2\|\Sigma\|)$, the following bound with probability at least $1/4$:

$$
R(\hat\theta)\ge \frac{t^2\|\Sigma\|}{a_1}\mathbf 1\left\{\frac{r_0(\Sigma)}{n\log(1+r_0(\Sigma))}\ge a_2\right\}.
$$

Here $\|\Sigma\|$ is the operator norm, $\log$ is the natural logarithm, and the outer risk expectation is over the training sample.
4. **Risk along covariance sequences.** The linked definition records the three limits $r_0(\Sigma_n)/n\to0$, $k_n^*/n\to0$, and $n/R_{k_n^*}(\Sigma_n)\to0$. The risk implications are separate: specify the mode of convergence and uniform parameter bounds for sufficiency, and the nonvanishing noise hypothesis for necessity of the last two limits. The claimed weaker first necessary limit, $r_0(\Sigma_n)/(n\log(1+r_0(\Sigma_n)))\to0$, needs a precise worst-case quantifier over $\theta^*$ and a justification of the zero limit: the fixed-threshold indicator in Theorem 4 alone does not imply it.

## Related topics

- [$r_k$ is at least one](one-le-eff-rank.md)

## Depends on

- [Hilbert-space linear regression with independent sub-Gaussian coordinates](hilbert-linear-regression-model.md)
- [Minimum-norm ridgeless linear regression estimator](double-descent-and-overparameterized-regression/minimum-norm-interpolating-linear-estimator.md)
- [Effective rank $r_k$](eff-rank.md)
- [Effective rank $R_k$](eff-rank-large.md)
- [First tail meeting the effective-rank threshold](effective-rank-cutoff.md)
- [Benign covariance sequence](benign-covariance-sequence.md)

## Proof depends on

- [The effective-rank cutoff minimizes the trace-bound objective](trace-bound-cutoff-minimization.md)

## Sources

- Benign Overfitting in Linear Regression (Bartlett, Long, Lugosi, Tsigler, PNAS 2020; arXiv:1906.11300) — arXiv / PNAS: Definition 1 (the model), Definitions 2–3, Theorem 4 and the discussion after it defining benign sequences. <https://arxiv.org/abs/1906.11300>
