# Sample sizes for naive Bayes and discriminative linear classification

Let $P$ be a joint law on $\mathcal X\times\{T,F\}$, with $\mathcal X=\{0,1\}^n$ or $[0,1]^n$ and $n\ge 1$. The training sample $S$ consists of $m\ge 1$ i.i.d. draws from $P$. A fresh pair $(X,Y)$ has law $P$ and is independent of $S$. In $\epsilon(h)=\Pr_P(h(X)\ne Y)$ the fitted rule is held fixed. Confidence refers to the draw of $S$ from $P^m$.

The following are Ng and Jordan's high-probability asymptotic rates, not inequalities for all positive $m,n$. Only Lemma 3 specifies a confidence level. In particular, $\log(m/n)$ is nonpositive for $m\le n$, and $\log n$ vanishes for $n=1$. The confidence and sample ranges to establish are listed under Expansion.

- **Discriminative linear classification** (Proposition 2, PDF p. 3). For $h_{\mathrm{Dis}}$ minimizing the training 0-1 error over the affine threshold rules $\mathcal H$, $\epsilon(h_{\mathrm{Dis}})\le\inf_{h\in\mathcal H}\epsilon(h)+O\big(\sqrt{(n/m)\log(m/n)}\big)$, and for a fixed $\epsilon_0>0$ the source gives $m=\Omega(n)$ as a sufficient choice for $\epsilon(h_{\mathrm{Dis}})\le\inf_{h\in\mathcal H}\epsilon(h)+\epsilon_0$. The source writes $\epsilon(h_{\mathrm{Dis},\infty})$ for this infimum.
- **Parameter estimates** (Lemma 3, PDF p. 4). If $p_0\le\pi_T\le 1-p_0$ for a fixed $p_0>0$, with fixed $\epsilon_1>0$, $0<\delta<1$ and smoothing parameter $\ell\ge 0$, the source gives a sufficient sample size of order $O(\epsilon_1^{-2}\log(n/\delta))$ (the lemma writes $\delta>0$; only the nontrivial confidence range is shown here). With probability at least $1-\delta$, $|\widehat\pi_b-\pi_b|\le\epsilon_1$ for both labels and, for every coordinate $i$ and label $b$, $|\widehat q_{ib}-q_{ib}|\le\epsilon_1$ (binary inputs) or $|\widehat\mu_{ib}-\mu_{ib}|\le\epsilon_1$ and $|\widehat\sigma_i^2-\sigma_i^2|\le\epsilon_1$ (continuous inputs).
- **Naive Bayes error** (Theorem 4, PDF pp. 4 and 5, equation (4)). If $p_0\le\pi_T\le 1-p_0$, and either $p_0\le q_{ib}\le 1-p_0$ for all $i,b$ (binary inputs) or $\sigma_i^2\ge p_0$ for all $i$ (continuous inputs), then $\epsilon(h_{\mathrm{Gen}})\le\epsilon(h_{\mathrm{Gen},\infty})+G\big(O(\sqrt{(\log n)/m})\big)$, where $G$ is the label-dependent threshold mass.
- **Logarithmic sample size** (Corollary 6, PDF p. 5 and the first line of PDF p. 7). Under the conditions of Theorem 4, if $G(\tau)\le\epsilon_0/2+F(\tau)$ for a fixed $\epsilon_0>0$ and a function $F$ independent of $n$ with $F(\tau)\to 0$ as $\tau\to 0$, the source gives $m=\Omega(\log n)$ as a sufficient choice for $\epsilon(h_{\mathrm{Gen}})\le\epsilon(h_{\mathrm{Gen},\infty})+\epsilon_0$.

The source writes $\Omega(n)$ and $\Omega(\log n)$ as sufficient sample sizes, not as lower bounds. The worst-case linear lower bound cited after Proposition 2 is a separate claim.

## Expansion

For each result, establish a training event of probability at least $1-\delta$ for $0<\delta<1$. The following are targets for making the rates precise, not constants or ranges supplied by the paper. Put $d=n+1$, the VC dimension of affine halfspaces in $\mathbb R^n$ with the intercept in (3), and $u=\log(8n/\delta)$, positive even for $n=1$.

- **Proposition 2.** For $m\ge 2d$, bound the excess error by a universal constant times $\sqrt{(d\log(2em/d)+\log(4/\delta))/m}$. Use the countable-domain VC inequality only on the binary cube. Supply a separate measurable uniform deviation argument on the continuous cube. For fixed $\epsilon_0,\delta$, give a sufficient threshold $m\ge C(\epsilon_0,\delta)d$ and treat the cited worst-case lower bound separately.
- **Lemma 3.** For fixed $p_0>0$, $\ell\ge 0$ and $0<\epsilon_1\le p_0/2$, prove simultaneous accuracy for $m\ge C(p_0,\ell)\epsilon_1^{-2}u$. Control both class counts, counting an absent class as failure, and bound the effect of binary smoothing. For continuous inputs, concentrate the pooled residual statistic even when it is zero. Cover larger tolerances by using $p_0/2$.
- **Theorem 4.** For $m\ge C'(p_0,\ell)u$, establish the good event with parameter errors at most $p_0/2$. Require both labels to occur and all fitted priors and binary feature probabilities to be at least $p_0/2$, including the probabilities of zero. For continuous inputs, use $\sigma_i^2\ge p_0$ and simultaneous concentration to ensure $\widehat\sigma_i^2\ge p_0/2>0$ before evaluating the fitted score. Bound $|\widehat L(x)-L_\infty(x)|$ uniformly by $K(p_0,\ell)n\sqrt{u/m}$, including the prior term, and use $G(K(p_0,\ell)\sqrt{u/m})$ for the excess error, including ties.
- **Corollary 6.** Under the stated condition on $G$, obtain a sufficient threshold $m\ge C''(p_0,\ell,F,\epsilon_0)u$ uniform in $n$.

## Depends on

- [Generative and discriminative fitting criteria](ng-jordan-fitting-criteria.md)
- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Naive Bayes log odds and the strict decision threshold](ng-jordan-naive-bayes-score.md)
- [Pooled covariance estimate](../gaussian-discriminant-analysis/mle-cov.md)
- [Class sample means](../gaussian-discriminant-analysis/mle-mean.md)
- [Label-dependent mass near the naive Bayes threshold](ng-jordan-margin-mass.md)
- [Concept class of affine halfspaces](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class.md)
- [Empirical risk minimizer](../../pac-learning/empirical-risk-minimization/is-erm.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [VC dimension of affine halfspaces](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class-vc-dim.md)
- [Exponential bound on the growth function](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-exp-pow.md)
- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md) for the binary cube only.
- [Empirical risk minimization under a uniform deviation bound](../../generalization-bounds-and-concentration/risk-le-add-two-mul-of-forall-abs-sub-le.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), §2, PDF pp. 2 and 3, equations (1) to (3); §3, PDF p. 3, Proposition 2 and the discussion after it, including the lower-bound attribution; PDF p. 4, Lemma 3 and its proof sketch; PDF pp. 4 and 5, Theorem 4, equation (4) and its proof sketch; PDF p. 5 and the first line of PDF p. 7, Corollary 6.
