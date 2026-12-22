# Binary mean-classifier bound for contrastive learning

Let $\mathcal F$ be a nonempty class of measurable representations $f:\mathcal X\to\mathbb R^d$ with $\|f(x)\|_2\le R$ for all $f,x$, where $R>0$. Draw $M\ge1$ independent latent-class triples $S$ with one negative each. Let $\hat f$ be an empirical contrastive minimizer over $\mathcal F$, assuming attainment and measurability of the random quantities involved.

Suppose the collision probability $\tau$ is less than one. Evaluate $\hat f$ on pairs drawn from $\rho^2$ conditioned on distinct classes, with uniform labels within the pair. Use the same hinge or base-two logistic loss in training and evaluation.

There is an absolute constant $C>0$, independent of $\mathcal F$, $d$, $R$, $M$, $\delta$, $\rho$ and the laws $\mathcal D_c$, with the following property. For $0<\delta\le1/2$, with probability at least $1-\delta$ over $S$, every $f\in\mathcal F$ satisfies

$$
L_{\mathrm{sup}}^\mu(\hat f)\le
\frac{L_{\mathrm{un}}(f)-\tau}{1-\tau}
+\frac{\mathrm{Gen}_M}{1-\tau},
\qquad
\mathrm{Gen}_M=C\left(
\frac{R\,\mathcal R_S(\mathcal F)}{M}
+ R^2\sqrt{\frac{\log(1/\delta)}{M}}
\right),
$$

where $\mathcal R_S$ is the unnormalized Rademacher average on $S$ and $\log$ is the natural logarithm.

## Depends on

- [Latent classes for contrastive sampling](contrastive-latent-classes.md)
- [Contrastive loss with one negative sample](contrastive-one-negative-loss.md)
- [Empirical risk minimizer](../../pac-learning/empirical-risk-minimization/is-erm.md)
- [Mean classifier on a binary task](contrastive-binary-mean-classifier.md)
- [Average binary loss of the mean classifier](contrastive-average-binary-loss.md)
- [Rademacher average on contrastive triples](contrastive-rademacher-average.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Generalization bound for contrastive loss with one negative](contrastive-generalization-bound.md)
- [Population contrastive bound for the mean classifier](contrastive-population-comparison.md)

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*](https://proceedings.mlr.press/v97/saunshi19a.html), ICML 2019, PMLR 97, §2, Definitions 2.1 to 2.3, and §4.1, Theorem 4.1 and its proof.
