# Statistical behavior and consistency of classification via convex risk minimization

Zhang, and Bartlett, Jordan and McAuliffe, showed that for classification-calibrated convex margin losses the excess classification risk is controlled by a function of the excess surrogate risk, which yields consistency of convex risk minimization.

**Theorem (Zhang, 2004; Bartlett–Jordan–McAuliffe, 2006).** Let $\phi : \mathbb{R} \to [0, \infty)$ be convex. For $\eta \in [0, 1]$ and $t \in \mathbb{R}$ let $C_\eta(t) = \eta\phi(t) + (1 - \eta)\phi(-t)$, $H(\eta) = \inf_t C_\eta(t)$ and $H^-(\eta) = \inf_{t(2\eta - 1) \le 0}C_\eta(t)$. Then $\phi$ is classification-calibrated, meaning $H^-(\eta) > H(\eta)$ for all $\eta \ne 1/2$, if and only if $\phi$ is differentiable at $0$ with $\phi'(0) < 0$. In that case, let $\psi$ be the convex hull (largest convex minorant) of $\tilde\psi(\theta) = H^-\bigl(\frac{1+\theta}{2}\bigr) - H\bigl(\frac{1+\theta}{2}\bigr)$ on $[0, 1]$; then $\psi(0) = 0$, $\psi(\theta) > 0$ for $\theta > 0$, and for every distribution of $(X, Y)$ on $\mathcal{X} \times \{-1, 1\}$ and every measurable $f : \mathcal{X} \to \mathbb{R}$,

$$
\psi\bigl(R(\mathrm{sign}\circ f) - R^*\bigr) \le R_\phi(f) - R_\phi^* ,
$$

where $R$ is the misclassification risk with Bayes risk $R^*$, $R_\phi(f) = \mathbb{E}\,\phi(Yf(X))$ and $R_\phi^* = \inf_g R_\phi(g)$ over all measurable $g$. Consequently, if $R_\phi(f_n) \to R_\phi^*$ then $R(\mathrm{sign}\circ f_n) \to R^*$; for example $\psi(\theta) = 1 - \sqrt{1 - \theta^2}$ for $\phi(t) = e^{-t}$ and $\psi(\theta) = \theta$ for the hinge loss.

## Expansion

The characterization of calibration for convex $\phi$: if $\phi'(0) < 0$, then for $\eta > 1/2$ the derivative of $C_\eta$ at $0$ is $(2\eta - 1)\phi'(0) < 0$, so the infimum over $t \le 0$ is strictly larger than the overall infimum; conversely, if $\phi$ is not differentiable at $0$ or $\phi'(0) \ge 0$, a wrong-sign minimizer exists for some $\eta \ne 1/2$. The excess-risk inequality is pointwise: conditional on $X = x$ with $\eta = \Pr[Y = 1 \mid X = x]$, the excess classification risk is $|2\eta - 1|\,\mathbf{1}[\text{wrong sign}]$, and the excess surrogate risk on a wrong-sign prediction is at least $H^-(\eta) - H(\eta) \ge \psi(|2\eta - 1|)$. Integrating and applying Jensen's inequality to the convex $\psi$ gives the bound. Consistency of an estimation procedure additionally requires $R_\phi$ of the selected predictors to converge to $R_\phi^*$, which needs both approximation and estimation conditions on the classes.

Key unstated prerequisites needed before this node is ready for formalization:

- Conditional surrogate risks $C_\eta$, the functions $H$ and $H^-$, and the $\psi$-transform.
- The characterization of classification calibration for convex margin losses by $\phi'(0) < 0$.
- Jensen's inequality for the convex $\psi$-transform.

## Depends on

- [Classification calibration of convex margin surrogates](classification-calibration-of-convex-margin-surrogates.md)

## Proof depends on

- [Classification calibration of convex margin surrogates](classification-calibration-of-convex-margin-surrogates.md)
- [The Bayes classifier is optimal](../bayes-classifier/is-bayes-estimator.md)

## Sources

- T. Zhang, "Statistical behavior and consistency of classification methods based on convex risk minimization", The Annals of Statistics 32(1) (2004), 56–85, [doi:10.1214/aos/1079120130](https://doi.org/10.1214/aos/1079120130) (excess-risk comparison for convex margin losses); P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, "Convexity, classification, and risk bounds", Journal of the American Statistical Association 101(473) (2006), 138–156, [doi:10.1198/016214505000000907](https://doi.org/10.1198/016214505000000907) (the $\psi$-transform and the characterization of calibrated convex losses).
