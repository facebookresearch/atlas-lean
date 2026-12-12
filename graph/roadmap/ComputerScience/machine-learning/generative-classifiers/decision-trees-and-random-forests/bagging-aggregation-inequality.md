# Bagging improves unstable predictors: Breiman's aggregation inequality

Averaging a predictor over random training sets never increases its mean squared error, and the improvement equals the predictor's variance over training sets, so bagging helps unstable procedures most.

**Theorem (Breiman's aggregation inequality).** Let $(X,Y)$ be a test pair with $\mathbb EY^2<\infty$, independent of a random training set $\mathcal L$, and let $\varphi(x,\mathcal L)$ be a real predictor with $\mathbb E\,\varphi(X,\mathcal L)^2<\infty$. Define the aggregated predictor $\varphi_A(x)=\mathbb E_{\mathcal L}\varphi(x,\mathcal L)$. Then

$$
\mathbb E_{X,Y}\big(Y-\varphi_A(X)\big)^2=\mathbb E_{\mathcal L}\mathbb E_{X,Y}\big(Y-\varphi(X,\mathcal L)\big)^2-\mathbb E_X\operatorname{Var}_{\mathcal L}\big(\varphi(X,\mathcal L)\big)\le\mathbb E_{\mathcal L}\mathbb E_{X,Y}\big(Y-\varphi(X,\mathcal L)\big)^2.
$$

For classification with predictors $\varphi(x,\mathcal L)\in\{1,\dots,J\}$, the voting aggregate $\varphi_A(x)=\arg\max_jQ(j\mid x)$, $Q(j\mid x)=\mathbb P_{\mathcal L}(\varphi(x,\mathcal L)=j)$, classifies $x$ as well as the Bayes rule whenever $\varphi$ is order-correct at $x$ (i.e. $\arg\max_jQ(j\mid x)=\arg\max_j\mathbb P(Y=j\mid X=x)$), and the probability of correct classification of $\varphi_A$ is at least that of $\varphi$ on the set of order-correct points.

## Expansion

Expand $\mathbb E_{\mathcal L}(Y-\varphi)^2$ conditionally on $(X,Y)$ as $(Y-\varphi_A)^2+\operatorname{Var}_{\mathcal L}\varphi$, which is the bias–variance identity; take expectations. For the classification part, compute the correct-classification probability of $\varphi$ at $x$ as $\sum_jQ(j\mid x)\mathbb P(Y=j\mid x)$ and compare with that of $\varphi_A$, which picks the largest posterior on order-correct points.

## Depends on

- [The bias-variance decomposition](../../supervised-learning/bias-variance-decomposition/integral-sq-noise-sub.md)

## Proof depends on

- [The bias-variance decomposition](../../supervised-learning/bias-variance-decomposition/integral-sq-noise-sub.md)

## Sources

- L. Breiman, *Bagging predictors*, Machine Learning 24(2) (1996), Section 4 (why bagging works). <https://doi.org/10.1007/BF00058655>
