# Black-box shift estimation for label shift

Under label shift, label importance weights solve a linear system built from the joint confusion matrix of any fixed black-box predictor, giving a consistent estimator whose error is governed by the smallest singular value of that matrix.

**Theorem (black-box shift estimation).** Let source and target distributions $P$ and $Q$ on $\mathcal{X} \times \{1, \dots, k\}$ satisfy the label-shift assumption $p(x \mid y) = q(x \mid y)$ for all $x, y$, and assume $p(y) > 0$ for every label, so that $w(y) = q(y)/p(y)$ is defined for all $y$ (the source's weaker condition $q(y) > 0 \Rightarrow p(y) > 0$ suffices for the labels that matter). Fix a predictor $f : \mathcal{X} \to \{1, \dots, k\}$, independent of the samples below. The joint confusion matrix $C \in \mathbb{R}^{k \times k}$, $C_{\hat y, y} = P(f(x) = \hat y, \ Y = y)$, and the target prediction distribution $\mu_{\hat y} = Q(f(x) = \hat y)$ satisfy

$$
\mu = C \, w .
$$

Assume $C$ is invertible and let $\sigma_{\min}$ be its smallest singular value. From $n$ labeled source samples and $m$ unlabeled target samples, independent of each other and of $f$, let $\widehat C$ and $\hat\mu$ be the empirical versions, and let $\hat w = \widehat C^{-1} \hat\mu$ when $\widehat C$ is invertible (and $\hat w = 0$ otherwise). There is a constant $C' > 0$ such that for all $n > 80 \log(n) \, \sigma_{\min}^{-2}$, with probability at least $1 - 3k n^{-10} - 2k m^{-10}$, the matrix $\widehat C$ is invertible and

$$
\| \hat w - w \|_2^2 \le \frac{C'}{\sigma_{\min}^2} \Bigl( \frac{\|w\|_2^2 \log n}{n} + \frac{k \log m}{m} \Bigr).
$$

The bound is governed by the smallest singular value because the perturbation argument uses $\|C^{-1}\|_{\mathrm{OP}} = 1/\sigma_{\min}$; a confusion matrix need not be symmetric, and its eigenvalues can be nonreal (for a predictor that permutes three equally likely labels cyclically, $C$ is a third of a cyclic permutation matrix).

## Expansion

Label shift implies that the law of $f(x)$ under $Q$ is the mixture of the class-conditional prediction laws under $P$ with weights $q(y)$, which is the identity $\mu = C w$ after dividing by $p(y)$. The error bound follows from matrix perturbation, $\|\widehat C^{-1} \hat\mu - C^{-1} \mu\| \le \|\widehat C^{-1}\|_{\mathrm{OP}} (\|\hat\mu - \mu\| + \|\widehat C - C\|_{\mathrm{OP}} \|w\|)$, with matrix concentration for the empirical confusion matrix, which also shows $\sigma_{\min}(\widehat C) \ge \sigma_{\min}/2$ on the high-probability event, and vector concentration for the prediction frequencies. Pages needed: the label-shift identity, singular values and the inverse operator norm, matrix Bernstein for the empirical confusion matrix, and vector concentration of empirical frequencies.

## Depends on

- [Target prediction loss from source covariate weights](../target-loss-from-covariate-weights.md)

## Proof depends on

- [Target prediction loss from source covariate weights](../target-loss-from-covariate-weights.md)

## Sources

- Z. C. Lipton, Y.-X. Wang and A. J. Smola, *Detecting and correcting for label shift with black box predictors*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 3122-3130, 2018; numbering of arXiv:1802.03916v3, Lemma 1 and Theorem 3. <https://arxiv.org/abs/1802.03916v3>
