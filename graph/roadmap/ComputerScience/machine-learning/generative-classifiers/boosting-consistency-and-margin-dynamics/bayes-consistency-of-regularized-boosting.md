# Lugosi-Vayatis Bayes-risk consistency of regularized boosting

Minimizing a convex empirical cost over scaled convex hulls of a VC base class, with the scale growing slowly, gives strongly Bayes-consistent classifiers.

**Theorem (Lugosi–Vayatis).** Let $(X,Y)\in\mathcal X\times\{-1,1\}$, let $\mathcal H$ be a class of $\{-1,1\}$-valued base classifiers with VC dimension $V<\infty$ whose convex hull is dense in the sense that $\inf_{F\in\lambda\operatorname{conv}(\mathcal H)}A(F)\to A^*$ as $\lambda\to\infty$, where $A(F)=\mathbb E\,\phi(-YF(X))$ for a strictly convex increasing differentiable cost $\phi$ with $\phi(0)=1$ and $\lim_{x\to-\infty}\phi(x)=0$ (e.g. $\phi(x)=e^x$ or $\log_2(1+e^x)$). Let $\hat F_n$ minimize the empirical cost $A_n(F)=\frac1n\sum_i\phi(-Y_iF(X_i))$ over $\lambda_n\operatorname{conv}(\mathcal H)$. If $\lambda_n\to\infty$ and

$$
\lambda_n\,\phi'(\lambda_n)\sqrt{\frac{\log n}{n}}\to0,
$$

then $L(\operatorname{sign}\hat F_n)\to L^*$ almost surely, for every distribution satisfying the density condition.

## Expansion

Decompose the excess cost into an approximation term, controlled by the density condition, and an estimation term, controlled by a Rademacher bound over $\lambda\operatorname{conv}(\mathcal H)$ with the Lipschitz constant $\phi'(\lambda)$ of the cost on $[-\lambda,\lambda]$ and the VC dimension of $\mathcal H$. Apply Borel–Cantelli to the resulting deviation bound under the stated rate condition, and transfer cost consistency to classification consistency by a comparison inequality for $\phi$.

## Depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Proof depends on

- [The exponential loss](../../online-learning-and-boosting/adaboost/exp-loss.md)
- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Sources

- G. Lugosi and N. Vayatis, *On the Bayes-risk consistency of regularized boosting methods*, Annals of Statistics 32(1) (2004), main consistency theorems. <https://doi.org/10.1214/aos/1079120129>
