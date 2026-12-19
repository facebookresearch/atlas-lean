# Zhang's excess-risk comparison inequality for convex margin losses

Excess misclassification risk is controlled by a power of the excess convex surrogate risk: linearly for the hinge loss and through a square root for logistic, exponential and squared losses.

**Theorem (Zhang's comparison inequality).** Let $(X,Y)\in\mathcal X\times\{-1,1\}$, $\eta(x)=\mathbb P(Y=1\mid X=x)$, and let $\phi:\mathbb R\to[0,\infty)$ be convex with $\phi'(0)<0$. Write $Q_\eta(\alpha)=\eta\phi(\alpha)+(1-\eta)\phi(-\alpha)$, $H(\eta)=\inf_\alpha Q_\eta(\alpha)$, $R_\phi(f)=\mathbb E\,\phi(Yf(X))$ and $R_\phi^*=\inf_fR_\phi(f)$. Suppose there are $c>0$ and $s\ge1$ with

$$
|\tfrac12-\eta|^{s}\le c^{s}\big(\phi(0)-H(\eta)\big)\qquad\text{for all }\eta\in[0,1].
$$

Then for every measurable $f:\mathcal X\to\mathbb R$,

$$
L(\operatorname{sign} f)-L^*\le 2c\,\big(R_\phi(f)-R_\phi^*\big)^{1/s},
$$

with $\operatorname{sign}(0)$ assigned to either label. The hypothesis holds with $s=1$ for the hinge loss $\phi(v)=(1-v)_+$, and with $s=2$ for the logistic loss $\log(1+e^{-v})$, the exponential loss $e^{-v}$ and the squared loss $(1-v)^2$.

## Expansion

Define the conditional surrogate risk and its infimum $H$. Show that on the event where $\operatorname{sign}f(x)$ disagrees with the Bayes label, convexity and $\phi'(0)<0$ give $Q_{\eta}(f(x))\ge\phi(0)$. Combine the excess-risk identity for classifiers with the hypothesis and Jensen's inequality for the convex map $t\mapsto t^s$ to obtain the bound. Verify the hypothesis for the four losses by computing $H$ explicitly.

## Depends on

- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Proof depends on

- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Sources

- T. Zhang, *Statistical behavior and consistency of classification methods based on convex risk minimization*, Annals of Statistics 32(1) (2004), Section 2 (comparison theorem) and Section 3 (examples). <https://doi.org/10.1214/aos/1079120130>
