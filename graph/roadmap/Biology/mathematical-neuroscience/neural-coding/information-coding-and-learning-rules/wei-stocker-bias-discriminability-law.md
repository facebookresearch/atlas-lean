# Wei-Stocker law relating perceptual bias to discriminability

If sensory encoding is efficient, with the square root of Fisher information proportional to the stimulus prior, then the bias of a Bayesian observer is proportional to the derivative of the squared discrimination threshold, a lawful link between bias and discriminability.

Let $\theta \in \mathbb{R}$ have a smooth positive prior density $p$, and let the measurement $m$ given $\theta$ have Fisher information $J(\theta)$ satisfying the efficient-coding constraint $\sqrt{J(\theta)} = c\, p(\theta)$, $c > 0$. Let $\hat\theta(m)$ be a Bayes estimator for a symmetric loss in a broad class (including squared error), with bias $b(\theta) = \mathbb{E}[\hat\theta \mid \theta] - \theta$, and let the discrimination threshold be $D(\theta) \propto J(\theta)^{-1/2}$.

**Theorem (Wei and Stocker, 2017).** Under the hypotheses above, to leading order in the noise level $1/c \to 0$,

$$
b(\theta) \propto \frac{d}{d\theta}\, D(\theta)^2 ,
$$

with a positive proportionality constant independent of $\theta$; the relation holds for both the posterior mean and other symmetric-loss estimators and predicts biases away from the prior peak.

## Depends on

None.

## Proof depends on

- [Fisher information](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Bayes' theorem for a linear-Gaussian observation](../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-linear-add-of-indep-fun.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Efficient-coding constraint relating Fisher information to the prior.
2. Small-noise expansion of the Bayesian estimator in the transformed sensory space.
3. Bias-discriminability proportionality and its independence from the loss function.

## Sources

- [X.-X. Wei and A. A. Stocker, *Lawful relation between perceptual bias and discriminability*, Proc. Natl. Acad. Sci. USA 114 (2017), 10244-10249](https://doi.org/10.1073/pnas.1619153114)
