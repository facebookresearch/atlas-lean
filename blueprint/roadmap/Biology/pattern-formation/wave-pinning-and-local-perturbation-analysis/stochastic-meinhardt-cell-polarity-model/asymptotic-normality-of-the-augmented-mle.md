# Asymptotic normality of the augmented MLE

This page concerns estimating the activator diffusivity $D_A$ of the stochastic Meinhardt cell-polarity model from local fluorescence measurements of the activator at a few points of the cell contour, while the inhibitor stays unobserved. It asks how the augmented maximum-likelihood estimator behaves as the spatial resolution of the measurements becomes finer.

**Model.** On the cell contour $\Lambda = \mathbb{R}/(L\mathbb{Z})$, over a fixed time horizon $0 \le t \le T$, an activator $A$ and inhibitor $I$ obey the stochastic Meinhardt reaction–diffusion system

$$\partial_t A = D_A\partial_x^2 A + f_A(A, I, x) + \sigma_A\xi_A, \qquad \partial_t I = D_I\partial_x^2 I + f_I(A, I) + \sigma_I\xi_I,$$

with independent space-time white noises $\xi_A, \xi_I$, noise levels $\sigma_A, \sigma_I$, diffusivities $D_A, D_I$,

$$f_A(y, x) = r_A\frac{\zeta(x)(b_A + y_1^2)}{(\zeta_I + |y_2|)(1 + \zeta_A y_1^2)} - r_A y_1, \qquad f_I(y) = b_I y_1 - r_I y_2,$$

for $y = (y_1, y_2) \in \mathbb{R}^2$ with positive rate and saturation constants $r_A, r_I, b_A, b_I, \zeta_A, \zeta_I$, and external signal $\zeta(x) = 1 - a\cos(2\pi x/L)$ (e.g. a chemoattractant gradient whose maximum defines the cell front). The initial data satisfy $(A_0, I_0) \in C^{2+s}(\Lambda; \mathbb{R}^2)$ with $0 < s < \tfrac12$, and $(A, I)$ is the unique mild solution from [Well-posedness of the stochastic Meinhardt model](well-posedness-of-the-stochastic-meinhardt-model.md).

**Estimator.** Activator fluorescence is observed through a point spread function: $A_\delta(t, x_k) = \langle A(t), K_{\delta,x_k}\rangle$, $K_{\delta,x_k}(x) = \delta^{-1/2}K((x - x_k)/\delta)$, at $M$ distinct locations $x_1, \dots, x_M \in \Lambda$, together with $A^\Delta_\delta(t, x_k) = \langle A(t), \partial_x^2 K_{\delta,x_k}\rangle$. Here $\delta > 0$ is the resolution, $K$ is a kernel on $\mathbb{R}$ and $\langle\cdot,\cdot\rangle$ is the inner product of $L^2(\Lambda)$. The augmented maximum-likelihood estimator (ignoring the nonlinear term) is

$$\hat D_{A,\delta} = \frac{\sum_{k=1}^M\int_0^T A^\Delta_\delta(t, x_k)\,dA_\delta(t, x_k)}{\sum_{k=1}^M\int_0^T \big(A^\Delta_\delta(t, x_k)\big)^2\,dt},$$

where $dA_\delta(t, x_k)$ is the stochastic (Itô) differential in time. $H^2(\mathbb{R})$ is the $L^2$-Sobolev space of order 2, $K'$ is the derivative of $K$, $N(0, v)$ is the centered normal law with variance $v$, and $\xrightarrow{d}$ denotes convergence in distribution.

**Theorem.** Let $K \in H^2(\mathbb{R})$, $K \ne 0$, have compact support and $\sigma_A > 0$. As the resolution $\delta \to 0$,

$$\delta^{-1}\big(\hat D_{A,\delta} - D_A\big) \xrightarrow{d} N\Big(0,\ D_A\frac{\Sigma}{MT}\Big), \qquad \Sigma = \frac{2\|K\|^2_{L^2(\mathbb{R})}}{\|K'\|^2_{L^2(\mathbb{R})}}.$$

The nonlinearity, the unobserved inhibitor and the signal $\zeta$ do not affect the limit.

## Proof sketch

Each local measurement satisfies $dA_\delta = D_A A^\Delta_\delta\,dt + \langle f_A, K_{\delta,x_k}\rangle dt + \sigma_A\|K\|\,dW_k$, a linear regression on $A^\Delta_\delta$ plus a nuisance drift. Here $W_k(t) = \langle W_A(t), K_{\delta,x_k}\rangle/\|K\|$ are Brownian motions, with $W_A(t) = \int_0^t \xi_A(r,\cdot)\,dr$ and $\|K\| = \|K\|_{L^2(\mathbb{R})}$. The observed Fisher information $\sum_k\int_0^T(A^\Delta_\delta)^2dt$ grows like $\delta^{-2}$, because the rough stochastic convolution dominates second derivatives at fine scales, whereas the reaction term is smoother and contributes only $O_P(\delta^{-1/2})$; a martingale central limit theorem then gives the $\delta$-rate. Without the noise ($\sigma_A = 0$) the estimator is biased, since the nonlinear drift no longer averages out.

## Sources

- Randolf Altmeyer, Till Bretschneider, Josef Janák and Markus Reiß, "Parameter Estimation in an SPDE Model for Cell Repolarization", *SIAM/ASA Journal on Uncertainty Quantification* 10 (2022), 179–199, <https://doi.org/10.1137/20m1373347>. Preprint version: arXiv:2010.06340 (2020), Section 4 (theorem on consistency and asymptotic normality of the augmented MLE), <https://doi.org/10.48550/arXiv.2010.06340>.
