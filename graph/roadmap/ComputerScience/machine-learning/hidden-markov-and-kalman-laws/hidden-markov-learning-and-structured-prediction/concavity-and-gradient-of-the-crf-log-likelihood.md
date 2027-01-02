# Concavity of the conditional random field log-likelihood and its moment-matching gradient

The conditional log-likelihood of a log-linear conditional random field is concave in the weights, and its gradient is empirical minus model-expected feature counts, so maximum likelihood is characterized by moment matching.

**Theorem (concavity and gradient).** Let $\mathcal Y$ be a finite set of label structures and $F:\mathcal X\times\mathcal Y\to\mathbb R^d$ a feature map, and define the conditional random field $p_\theta(y\mid x)=\exp(\langle\theta,F(x,y)\rangle)/Z_\theta(x)$ with $Z_\theta(x)=\sum_{y'\in\mathcal Y}\exp(\langle\theta,F(x,y')\rangle)$. For training pairs $(x^{(i)},y^{(i)})_{i=1}^n$ the log-likelihood $\ell(\theta)=\sum_i\log p_\theta(y^{(i)}\mid x^{(i)})$ is concave and smooth on $\mathbb R^d$, with

$$
\nabla\ell(\theta)=\sum_{i=1}^{n}\Big(F(x^{(i)},y^{(i)})-\mathbb E_{p_\theta(\cdot\mid x^{(i)})}F(x^{(i)},Y)\Big),\qquad \nabla^2\ell(\theta)=-\sum_{i=1}^n\operatorname{Cov}_{p_\theta(\cdot\mid x^{(i)})}F(x^{(i)},Y).
$$

$\ell$ is strictly concave iff the vectors $F(x^{(i)},y)-F(x^{(i)},y')$ span $\mathbb R^d$. For linear-chain CRFs the expectations are computed exactly by the forward–backward algorithm.

## Expansion

$\log Z_\theta(x)$ is a log-sum-exp of linear functions of $\theta$, hence convex, with gradient the expected features and Hessian their covariance; $\ell$ is a sum of linear terms minus these. The covariance is positive definite exactly when feature differences span the space. A good expansion adds pages for the log-partition function of a CRF, its derivatives and the forward–backward computation of expected features.

## Depends on

- [Linear-chain conditional random field](../../probabilistic-graphical-models/conditional-random-fields/chain-crf.md)
- [Partition function of a chain CRF](../../probabilistic-graphical-models/conditional-random-fields/partition.md)
- [The chain CRF of a hidden Markov model](../../probabilistic-graphical-models/conditional-random-fields/hmm-to-crf.md)

## Proof depends on

- [Linear-chain conditional random field](../../probabilistic-graphical-models/conditional-random-fields/chain-crf.md)
- [Partition function of a chain CRF](../../probabilistic-graphical-models/conditional-random-fields/partition.md)
- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)

## Sources

- J. Lafferty, A. McCallum, F. Pereira, *Conditional random fields: probabilistic models for segmenting and labeling sequence data*, Proceedings of the 18th International Conference on Machine Learning (ICML 2001), pp. 282-289, 2001. Section 4 (parameter estimation). [https://repository.upenn.edu/cis_papers/159/](https://repository.upenn.edu/cis_papers/159/)
- C. Sutton, A. McCallum, *An introduction to conditional random fields*, Foundations and Trends in Machine Learning 4(4):267-373, 2012. Section 5.1 (maximum likelihood; concavity and gradient). <https://doi.org/10.1561/2200000013>
