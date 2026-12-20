# Ichimura semiparametric least squares for single-index models

Minimizing squared residuals from leave-one-out kernel regressions on a candidate index estimates single-index coefficients at the root-n rate; with inverse-variance weights, when the variance depends only on the index, it attains the efficiency bound.

**Setting.** Let $(Y_i,X_i)$ be i.i.d. with $E Y^2<\infty$ and $E[Y\mid X]=G(V)$, $V=X_1+X_2^\top\theta_0$, where $X_1$ is continuously distributed given $X_2$ (scale normalization), $X$ has no constant, $G$ is differentiable and nonconstant, and $\theta_0$ is interior to a compact $\Theta$. Let $\hat G_{-i}(v;\theta)$ be the leave-one-out kernel regression of $Y$ on $X_1+X_2^\top\theta$, for the displayed variance and efficiency-bound formulas take a fixed trimming set $A=\{X:X_1+X_2^\top\theta_0\in A_V\}$ measurable with respect to the true index, on which the index density is bounded away from zero. Let $W(X)>0$ be a weight and assume $\sigma^2(X)$ is bounded away from zero on $A$ for inverse-variance weighting. The weighted SLS estimator is

$$
\hat\theta=\arg\min_{\theta\in\Theta}\sum_{i=1}^nW(X_i)\mathbf{1}\{X_i\in A\}\big(Y_i-\hat G_{-i}(X_{1i}+X_{2i}^\top\theta;\theta)\big)^2.
$$

**Theorem (Ichimura 1993).** Under the identification, smoothness and bandwidth conditions of Ichimura (1993), with $W\equiv 1$, $\sqrt{n}(\hat\theta-\theta_0)\xrightarrow{d}N(0,V^{-1}\Sigma V^{-1})$, where with $\tilde X_2=X_2-E[X_2\mid V]$ and $\sigma^2(X)=\operatorname{Var}(Y\mid X)$,

$$
V=E[\mathbf{1}_AG'(V)^2\tilde X_2\tilde X_2^\top],\qquad \Sigma=E[\mathbf{1}_A\sigma^2(X)G'(V)^2\tilde X_2\tilde X_2^\top],
$$

and $V$ is assumed nonsingular. If $\sigma^2(X)$ depends on $X$ only through $V$ and $W=1/\sigma^2$, the variance becomes $\{E[\mathbf{1}_A\sigma^{-2}G'(V)^2\tilde X_2\tilde X_2^\top]\}^{-1}$, the semiparametric efficiency bound on $A$.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

None.

## Expansion

- Prove uniform convergence of $\hat G_{-i}(\cdot;\theta)$ over $\theta$ and the trimming set, giving consistency.
- Expand the first-order condition; the derivative of $G(\cdot;\theta)$ with respect to $\theta$ produces the centered regressor $\tilde X_2$.
- Show kernel estimation errors contribute $o_p(n^{-1/2})$ and apply the central limit theorem.

## Sources

- H. Ichimura (1993), [Semiparametric least squares (SLS) and weighted SLS estimation of single-index models](https://doi.org/10.1016/0304-4076(93)90114-k), Journal of Econometrics 58, 71-120.
