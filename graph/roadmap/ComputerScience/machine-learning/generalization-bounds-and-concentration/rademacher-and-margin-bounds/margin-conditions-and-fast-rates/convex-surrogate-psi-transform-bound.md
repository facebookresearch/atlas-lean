# Bartlett-Jordan-McAuliffe excess-risk comparison for convex surrogates

For a classification-calibrated margin loss, the $\psi$-transform of the excess $0$-$1$ risk is bounded by the excess surrogate risk, so surrogate consistency implies Bayes consistency, with sharper power laws under low noise.

Let $\phi : \mathbb{R} \to [0, \infty)$ be a measurable margin loss, $\eta \in [0,1]$, and define $C_\eta(\alpha) = \eta\phi(\alpha) + (1 - \eta)\phi(-\alpha)$, $H(\eta) = \inf_\alpha C_\eta(\alpha)$ and $H^-(\eta) = \inf_{\alpha(2\eta - 1) \le 0} C_\eta(\alpha)$. Let $\tilde\psi(\theta) = H^-\big(\frac{1+\theta}{2}\big) - H\big(\frac{1+\theta}{2}\big)$ for $\theta \in [0,1]$ and $\psi$ its convex lower envelope (Fenchel-Legendre biconjugate) on $[0,1]$. For measurable $f : \mathcal{X} \to \mathbb{R}$ classify by $\operatorname{sgn}(f)$ with the fixed tie convention $\operatorname{sgn}(0) = 1$; let $R(f) = \Pr(\operatorname{sgn}(f(X)) \ne Y)$, $R_\phi(f) = \mathbb{E}\phi(Yf(X)) \in [0, \infty]$ with $Y \in \{-1,+1\}$, and $R^\star, R_\phi^\star$ the infima over measurable $f$, assuming $R_\phi^\star < \infty$.

**Theorem (Bartlett-Jordan-McAuliffe).** For every measurable $f$ and every distribution of $(X, Y)$,

$$
\psi\big(R(f) - R^\star\big) \le R_\phi(f) - R_\phi^\star ,
$$

with the right side possibly $+\infty$. Moreover $\phi$ is classification-calibrated if and only if $\psi(\theta) > 0$ for all $\theta \in (0,1]$, in which case $R_\phi(f_n) \to R_\phi^\star$ implies $R(f_n) \to R^\star$. Under Tsybakov's low-noise condition $\Pr(\operatorname{sgn}(f(X)) \ne \operatorname{sgn}(2\eta(X) - 1)) \le c(R(f) - R^\star)^{\alpha}$ for all $f$, with $c > 0$ and $\alpha \in [0,1]$, every $f$ with $\theta = R(f) - R^\star > 0$ satisfies $c\,\theta^{\alpha}\psi\big(\theta^{1-\alpha}/(2c)\big) \le R_\phi(f) - R_\phi^\star$; when $\theta = 0$ the bound is trivial.

## Expansion

Write the excess $0$-$1$ risk as $\mathbb{E}[|2\eta(X) - 1| \mathbf{1}\{\operatorname{sign} f(X) \ne \operatorname{sign}(2\eta(X) - 1)\}]$; on points where $f$ has the wrong sign the conditional excess surrogate risk is at least $\tilde\psi(|2\eta(X) - 1|)$, and Jensen's inequality for the convex minorant $\psi$ moves the expectation inside. Calibration is equivalent to positivity of $\psi$ by the definition of $H^-$. A good expansion adds pages for the $\psi$-transform, its convexity properties and the computation of $\psi$ for hinge, logistic, exponential and squared losses.

## Depends on

- [Classification-calibrated loss](../../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)

## Proof depends on

- [Classification-calibrated loss](../../../supervised-learning/classification-calibrated-losses/is-classification-calibrated.md)

## Sources

- Peter L. Bartlett, Michael I. Jordan, Jon D. McAuliffe, *Convexity, classification, and risk bounds*, Journal of the American Statistical Association 101(473) (2006), Theorem 1, Theorem 3 and Section 2 (psi-transform comparison and low-noise refinement). <https://doi.org/10.1198/016214505000000907>
