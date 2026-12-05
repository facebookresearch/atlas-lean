# Equivalence of net-benefit maximization and Bayes threshold classification

Maximizing Vickers–Elkin net benefit at threshold probability $p_t$ is affine-equivalent to minimizing expected asymmetric Bayes classification loss with cost ratio $p_t / (1 - p_t)$, is achieved by thresholding the calibrated posterior risk at $p_t$, and dominates both treat-all and treat-none strategies.

**Theorem.** Let $D \in \{0, 1\}$ have prevalence $\pi = \mathbb{P}(D = 1) \in (0, 1)$, let $X$ be an observable feature vector with calibrated posterior risk $R(X) = \mathbb{P}(D = 1 \mid X)$, and fix $p_t \in (0, 1)$. Assign asymmetric decision loss $L(0, 0) = L(1, 1) = 0$, false-negative loss $L_{\mathrm{FN}} = 1$, and false-positive loss $L_{\mathrm{FP}} = p_t / (1 - p_t) > 0$.

**1. (Affine equivalence to Bayes risk.)** For every measurable binary rule $\hat{D} = \delta(X) \in \{0, 1\}$, the [decision-curve net benefit](decision-curve-net-benefit.md) satisfies

$$\mathrm{NB}(\delta(X); p_t) = \pi - \mathbb{E}\bigl[L(D, \delta(X))\bigr] = \mathbb{E}\Bigl[\delta(X)\,\frac{R(X) - p_t}{1 - p_t}\Bigr].$$

**2. (Bayes optimality and dominance.)** Over all measurable decision rules $\delta(X) \in \{0, 1\}$, net benefit at $p_t$ is maximized by the Bayes threshold rule $\delta^*(X) = \mathbf{1}_{\{R(X) \ge p_t\}}$ (and equally by $\mathbf{1}_{\{R(X) > p_t\}}$), attaining

$$\mathrm{NB}(\delta^*(X); p_t) = \frac{1}{1 - p_t}\,\mathbb{E}\bigl[(R(X) - p_t)_+\bigr] \ge \max\bigl(0,\, \mathrm{NB}_{\mathrm{all}}(p_t)\bigr),$$

with strict dominance over both treat-all and treat-none whenever $\mathbb{P}(R(X) > p_t) > 0$ and $\mathbb{P}(R(X) < p_t) > 0$.

**Proof sketch.** Expanding expected loss gives

$$\mathbb{E}[L(D, \hat{D})] = \mathbb{P}(D = 1, \hat{D} = 0) + \frac{p_t}{1 - p_t}\,\mathbb{P}(D = 0, \hat{D} = 1) = \pi - \mathrm{NB}(\hat{D}; p_t).$$

Conditioning on $X$ yields

$$\mathrm{NB}(\delta(X); p_t) = \mathbb{E}\Bigl[\delta(X)\Bigl(R(X) - (1 - R(X))\frac{p_t}{1 - p_t}\Bigr)\Bigr] = \mathbb{E}\Bigl[\delta(X)\,\frac{R(X) - p_t}{1 - p_t}\Bigr],$$

proving (1). Pointwise on $\delta(X) \in \{0, 1\}$, the integrand is maximized by setting $\delta(X) = 1$ when $R(X) > p_t$ and $0$ when $R(X) < p_t$ (matching the [Bayes rule for binary classification](../binary-unequal-cost-bayes-adapter/bayes-rule-for-binary-classification.md)), yielding $(1 - p_t)^{-1} \mathbb{E}[(R(X) - p_t)_+]$. Since $(u)_+ \ge 0$ (strict iff $u > 0$) and $(u)_+ \ge u$ (strict iff $u < 0$), taking expectations yields $\mathbb{E}[(R(X) - p_t)_+] > 0$ iff $\mathbb{P}(R(X) > p_t) > 0$ and $\mathbb{E}[(R(X) - p_t)_+] > \mathbb{E}[R(X) - p_t] = \pi - p_t$ iff $\mathbb{P}(R(X) < p_t) > 0$, proving (2).

## Depends on

- [Decision-curve net benefit](decision-curve-net-benefit.md)
- [Bayes rule for binary classification](../binary-unequal-cost-bayes-adapter/bayes-rule-for-binary-classification.md)

## Proof depends on

- [Decision-curve net benefit](decision-curve-net-benefit.md)
- [Bayes rule for binary classification](../binary-unequal-cost-bayes-adapter/bayes-rule-for-binary-classification.md)

## Sources

- V. Rousson and T. Zumbrunn, "Decision curve analysis revisited: overall net benefit, relationships to ROC curve analysis, and application to case-control studies", *BMC Medical Informatics and Decision Making* 11 (2011), 45 (equivalence to expected loss and threshold optimality), <https://doi.org/10.1186/1472-6947-11-45>.
- A. J. Vickers and E. B. Elkin, "Decision curve analysis: a novel method for evaluating prediction models", *Medical Decision Making* 26(6) (2006), 565–574, <https://doi.org/10.1177/0272989X06295361>.
