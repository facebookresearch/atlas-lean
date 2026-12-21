# Consistency of one-class SVMs for density level set estimation

With fixed regularization and Gaussian bandwidth shrinking at a suitable rate, regularized kernel methods converge to an explicit pointwise limit; in particular the one-class SVM is a consistent density level set estimator in excess mass.

**Theorem (Vert–Vert).** Let $(X,Y)\in\mathbb R^d\times\{-1,1\}$ have law $P$, where $X$ has a bounded density $\rho$ supported in a compact set and $\eta(x)=P(Y=1\mid X=x)$. Let $k_\sigma(x,x')=(\sqrt{2\pi}\sigma)^{-d}\exp(-\|x-x'\|^2/(2\sigma^2))$ be the normalized Gaussian kernel with RKHS $\mathcal H_\sigma$, fix $\lambda>0$, and for a convex Lipschitz loss $\phi$ let

$$
\hat f_\sigma=\arg\min_{f\in\mathcal H_\sigma}\frac1n\sum_{i=1}^n\phi(Y_if(X_i))+\lambda\|f\|_{\mathcal H_\sigma}^2,\qquad f_{\phi,0}(x)=\arg\min_{\alpha\in\mathbb R}\Big(\rho(x)\big[\eta(x)\phi(\alpha)+(1-\eta(x))\phi(-\alpha)\big]+\lambda\alpha^2\Big).
$$

1. If $f_{\phi,0}$ is integrable and the bandwidth satisfies $\sigma_n\to0$ and $n\sigma_n^{d+\epsilon}\to\infty$ for some $\epsilon>0$ (it must not decay too fast, so that the estimation terms of the source's Theorem 3 vanish), then $R_{\phi,0}(\hat f_{\sigma_n})\to\inf_fR_{\phi,0}(f)$ in probability, where $R_{\phi,0}(f)=\mathbb E\phi(Yf(X))+\lambda\|f\|_{L^2}^2$; consequently $\|\hat f_{\sigma_n}-f_{\phi,0}\|_{L^2}\to0$, and for the hinge loss the classification error converges to the Bayes risk, although $\lambda$ stays fixed.
2. (one-class SVM) With labels absent, let $\hat f_\sigma=\arg\min_{f\in\mathcal H_\sigma}\frac1n\sum_i\phi(f(X_i))+\lambda\|f\|_{\mathcal H_\sigma}^2$ for the hinge loss, and let $\rho_\lambda=\min\{\rho/(2\lambda),1\}$. Under the same bandwidth condition and $\lim_{h\to0}\omega(\rho_\lambda,h)=0$ (modulus of continuity in $L^1$), $\|\hat f_\sigma-\rho_\lambda\|_{L^2}\to0$ in probability; and for $0<\mu<2\lambda<\sup\rho$, with $C_\mu=\{\rho\ge\mu\}$ and $\hat C_\mu=\{\hat f_\sigma\ge\mu/(2\lambda)\}$, the excess mass $H_P(C)=P(C)-\mu\operatorname{Leb}(C)$ satisfies $H_P(C_\mu)-H_P(\hat C_\mu)\to0$ in probability.

## Expansion

Show that the normalized Gaussian RKHS norm of a fixed smooth function decreases to its $L^2$ norm as $\sigma\to0$, so the regularized population risk converges to $R_{\phi,0}$, minimized pointwise by $f_{\phi,0}$. Bound the estimation error with covering numbers of Gaussian RKHS balls and the approximation error with the $L^1$ modulus of continuity of $f_{\phi,0}$, with the bandwidth schedule balancing them: the estimation terms are of order $(1/\sigma)^{[2+(2-p)(1+\delta)]d/(2+p)}n^{-2/(2+p)}$ for any $0<p<2$, $\delta>0$, which vanish when $n\sigma_n^{d+\epsilon}\to\infty$ by taking $p$ close to $2$ and $\delta$ small. A bandwidth decaying too fast (for example $e^{-n}$) leaves the estimator essentially zero away from the sample, so a lower limit on $\sigma_n$ is necessary. $L^2$ convergence follows from strong convexity of $R_{\phi,0}$, Bayes consistency from calibration of the limit, and excess-mass consistency of the one-class level sets from the explicit limit $\rho_\lambda$; excess mass is insensitive to the tie set $\{\rho=\mu\}$.

## Depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)

## Proof depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md)

## Sources

- R. Vert and J.-P. Vert, *Consistency and convergence rates of one-class SVMs and related algorithms*, Journal of Machine Learning Research 7 (2006), Theorem 3, Lemma 1, Theorems 6, 8 and 9. [https://jmlr.org/papers/v7/vert06a.html](https://jmlr.org/papers/v7/vert06a.html)
