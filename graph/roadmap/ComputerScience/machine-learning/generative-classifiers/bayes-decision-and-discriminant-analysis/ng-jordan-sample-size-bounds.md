# Sample sizes for naive Bayes and discriminative linear classification

This node covers the sample-size results of Ng and Jordan for the naive Bayes pair, with labels $T,F$, inputs in $\mathcal X=\{0,1\}^n$ or $[0,1]^n$ with $n\ge 1$, $m\ge 1$ independent training examples, and $\epsilon(h)=\Pr(h(X)\ne Y)$ the error on a fresh example. The source states each result below with high probability and gives a confidence level only in Lemma 3.

- **Discriminative linear classification** (Proposition 2, PDF p. 3). For $h_{\mathrm{Dis}}$ minimizing the training 0-1 error over the affine threshold rules $\mathcal H$, $\epsilon(h_{\mathrm{Dis}})\le\inf_{h\in\mathcal H}\epsilon(h)+O\big(\sqrt{(n/m)\log(m/n)}\big)$, and for a fixed $\epsilon_0>0$ the source gives $m=\Omega(n)$ as a sufficient choice for $\epsilon(h_{\mathrm{Dis}})\le\inf_{h\in\mathcal H}\epsilon(h)+\epsilon_0$. The source writes $\epsilon(h_{\mathrm{Dis},\infty})$ for this infimum.
- **Parameter estimates** (Lemma 3, PDF p. 4). If $p_0\le\pi_T\le 1-p_0$ for a fixed $p_0>0$, and $\epsilon_1,\delta>0$ and the smoothing parameter $\ell\ge 0$ are fixed, then $m=O(\epsilon_1^{-2}\log(n/\delta))$ examples give, with probability at least $1-\delta$, $|\widehat\pi_b-\pi_b|\le\epsilon_1$ for both labels and, for every coordinate $i$ and label $b$, $|\widehat q_{ib}-q_{ib}|\le\epsilon_1$ (binary inputs) or $|\widehat\mu_{ib}-\mu_{ib}|\le\epsilon_1$ and $|\widehat\sigma_i^2-\sigma_i^2|\le\epsilon_1$ (continuous inputs).
- **Naive Bayes error** (Theorem 4, PDF pp. 4 and 5, equation (4)). If $p_0\le\pi_T\le 1-p_0$, and either $p_0\le q_{ib}\le 1-p_0$ for all $i,b$ (binary inputs) or $\sigma_i^2\ge p_0$ for all $i$ (continuous inputs), then $\epsilon(h_{\mathrm{Gen}})\le\epsilon(h_{\mathrm{Gen},\infty})+G\big(O(\sqrt{(\log n)/m})\big)$, where $G$ is the label-dependent threshold mass.
- **Logarithmic sample size** (Corollary 6, PDF p. 5 and the first line of PDF p. 7). Under the conditions of Theorem 4, if $G(\tau)\le\epsilon_0/2+F(\tau)$ for a fixed $\epsilon_0>0$ and a function $F$ independent of $n$ with $F(\tau)\to 0$ as $\tau\to 0$, the source gives $m=\Omega(\log n)$ as a sufficient choice for $\epsilon(h_{\mathrm{Gen}})\le\epsilon(h_{\mathrm{Gen},\infty})+\epsilon_0$.

The source writes $\Omega(n)$ and $\Omega(\log n)$ as sufficient sample sizes, not as lower bounds. The worst-case linear lower bound cited after Proposition 2 is a separate claim.

## Expansion

A good expansion gives each result its own page once its quantifiers and proof are settled:

- Proposition 2: fix the confidence level and the range of $m/n$ for the displayed rate; apply the countable-domain uniform deviation inequality on the binary cube and supply a version for the continuous cube, measurability included; reconcile the dimension $n$ used after Proposition 2 with the intercept in (3), which gives affine halfspaces in $\mathbb R^n$ VC dimension $n+1$; locate a proof, with its accuracy and confidence ranges, of the worst-case lower bound cited there.
- Lemma 3: say what the constant in $O(\epsilon_1^{-2}\log(n/\delta))$ may depend on; for binary inputs with $\ell=0$ and $\epsilon_1\le p_0/2$, justify the union bound of the proof sketch, counting a missing class as failure; extend to every fixed $\epsilon_1>0$ and control the $O(1/m)$ change from positive smoothing on the good class-count event; specify the continuous prior and shared-variance estimates and supply the bounded-input concentration argument, samples with zero within-class variance included.
- Theorem 4: fix the confidence level and the constant in the argument of $G$; find the sample regime in which the estimates keep fitted probabilities or variances away from zero; bound $|\widehat L(x)-L_\infty(x)|$ uniformly by $O(n\sqrt{(\log n)/m})$ for each input type, prior term included; show that a correct population decision can turn into an error only on the event defining $G$, the endpoint cases at zero included.
- Corollary 6: make the high-probability bound of Theorem 4 precise enough to choose the sample-size multiplier uniformly in $n$ for the given $F$ and $\epsilon_0$.

## Depends on

- [Generative and discriminative fitting criteria](ng-jordan-fitting-criteria.md)
- [Naive Bayes parameters for binary and bounded continuous inputs](ng-jordan-naive-bayes-parameters.md)
- [Naive Bayes log odds and the strict decision threshold](ng-jordan-naive-bayes-score.md)
- [Label-dependent mass near the naive Bayes threshold](ng-jordan-margin-mass.md)
- [Concept class of affine halfspaces](../../pac-learning/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class.md)
- [Empirical risk minimizer](../../pac-learning/empirical-risk-minimization/is-erm.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [VC dimension of affine halfspaces](../../pac-learning/sample-complexity-and-combinatorial-dimensions/vc-dimension-of-affine-halfspaces/halfspace-class-vc-dim.md)
- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../pac-learning/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Empirical risk minimization under a uniform deviation bound](../../generalization-bounds-and-concentration/risk-le-add-two-mul-of-forall-abs-sub-le.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), §2, PDF pp. 2 and 3, equations (1) to (3); §3, PDF p. 3, Proposition 2 and the discussion after it, including the lower-bound attribution; PDF p. 4, Lemma 3 and its proof sketch; PDF pp. 4 and 5, Theorem 4, equation (4) and its proof sketch; PDF p. 5 and the first line of PDF p. 7, Corollary 6.
