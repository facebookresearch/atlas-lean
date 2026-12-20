# Horowitz smoothed maximum score estimator

Replacing the indicator in the maximum score objective by a smooth distribution-type function with shrinking bandwidth yields an asymptotically normal estimator whose rate approaches root-n as the assumed smoothness grows.

**Setting.** Let $Y=\mathbf{1}\{X_1+\tilde X^\top\tilde\beta+U>0\}$ with $\operatorname{Med}(U\mid X)=0$, the coefficient of the continuous regressor $X_1$ normalized to $1$, and Manski's identification conditions. Let $K$ be bounded and differentiable with $K(v)\to 0$ as $v\to-\infty$, $K(v)\to 1$ as $v\to\infty$, and $K'$ a kernel of order $s\ge 2$; let $h_n\to 0$. Assume the smoothness of order $s$ of the conditional distributions required in Horowitz (1992).

**Theorem (Horowitz 1992).** Let $\hat b_n$ maximize

$$
S_n(b)=\frac{1}{n}\sum_{i=1}^n(2Y_i-1)K\Big(\frac{X_{1i}+\tilde X_i^\top b}{h_n}\Big).
$$

Then $\hat b_n\to\tilde\beta$ in probability, and if $nh_n^{2s+1}\to\lambda\in(0,\infty)$,

$$
n^{s/(2s+1)}(\hat b_n-\tilde\beta)\xrightarrow{d}N(\mu,\Omega),
$$

with asymptotic bias $\mu$ and covariance $\Omega$ given explicitly in terms of $\lambda$, $K$ and the model, both consistently estimable. The rate can be made arbitrarily close to $n^{-1/2}$ by taking $s$ large.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

- [Manski maximum score identification and consistency](manski-maximum-score-consistency.md)

## Expansion

- Show the smoothed objective converges uniformly to the maximum score population criterion, giving consistency.
- Taylor-expand the smoothed first-order condition; the gradient has bias of order $h_n^s$ and variance of order $(nh_n)^{-1}$.
- Balance the two at $nh_n^{2s+1}\to\lambda$ and apply a Lyapunov central limit theorem.

## Sources

- J. L. Horowitz (1992), [A Smoothed Maximum Score Estimator for the Binary Response Model](https://doi.org/10.2307/2951582), Econometrica 60(3), 505-531.
