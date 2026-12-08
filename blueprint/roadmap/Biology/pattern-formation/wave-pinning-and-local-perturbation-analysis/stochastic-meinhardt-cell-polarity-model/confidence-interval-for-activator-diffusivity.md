# Confidence interval for activator diffusivity

This page concerns the uncertainty of the augmented maximum-likelihood estimate of the activator diffusivity $D_A$ in the stochastic Meinhardt cell-polarity model, computed from local measurements at resolution $\delta$. It asks which interval around the estimate covers $D_A$ with a prescribed probability when $\delta$ is small.

**Setting.** On the cell contour $\Lambda = \mathbb{R}/(L\mathbb{Z})$, over a fixed time horizon $0 \le t \le T$, the activator $A$ and inhibitor $I$ obey the stochastic Meinhardt reaction–diffusion system

$$\partial_t A = D_A\partial_x^2 A + f_A(A, I, x) + \sigma_A\xi_A, \qquad \partial_t I = D_I\partial_x^2 I + f_I(A, I) + \sigma_I\xi_I,$$

with activator diffusivity $D_A$, noise level $\sigma_A$, independent space-time white noises $\xi_A, \xi_I$ and the Meinhardt reaction terms $f_A, f_I$ with external signal $\zeta$, as on [Asymptotic normality of the augmented MLE](asymptotic-normality-of-the-augmented-mle.md). Activator fluorescence is observed through a point spread function: $A_\delta(t, x_k) = \langle A(t), K_{\delta,x_k}\rangle$, $K_{\delta,x_k}(x) = \delta^{-1/2}K((x - x_k)/\delta)$, at $M$ distinct locations $x_1, \dots, x_M \in \Lambda$, together with $A^\Delta_\delta(t, x_k) = \langle A(t), \partial_x^2 K_{\delta,x_k}\rangle$, where $\langle\cdot,\cdot\rangle$ is the inner product of $L^2(\Lambda)$. The augmented maximum-likelihood estimator is

$$\hat D_{A,\delta} = \frac{\sum_{k=1}^M\int_0^T A^\Delta_\delta(t, x_k)\,dA_\delta(t, x_k)}{\sum_{k=1}^M\int_0^T \big(A^\Delta_\delta(t, x_k)\big)^2\,dt},$$

and $\Sigma = 2\|K\|^2_{L^2(\mathbb{R})}/\|K'\|^2_{L^2(\mathbb{R})}$. For $0 < \alpha < 1$, $q_{1-\alpha/2}$ is the standard normal $(1-\alpha/2)$-quantile. An interval is an asymptotic $(1-\alpha)$ confidence interval when the probability that it contains $D_A$ tends to $1-\alpha$ as $\delta \to 0$. The interval below is built from the normal limit of $\delta^{-1}(\hat D_{A,\delta} - D_A)$ on [Asymptotic normality of the augmented MLE](asymptotic-normality-of-the-augmented-mle.md).

**Theorem.** Let $K \in H^2(\mathbb{R})$ (the $L^2$-Sobolev space of order 2), $K \ne 0$, have compact support, let $\sigma_A > 0$ and $0 < \alpha < 1$. As the resolution $\delta \to 0$, $\hat D_{A,\delta} \pm \delta(MT)^{-1/2}(\hat D_{A,\delta}\Sigma)^{1/2}q_{1-\alpha/2}$ is an asymptotic $(1-\alpha)$ confidence interval for $D_A$.

## Sources

- Randolf Altmeyer, Till Bretschneider, Josef Janák and Markus Reiß, "Parameter Estimation in an SPDE Model for Cell Repolarization", *SIAM/ASA Journal on Uncertainty Quantification* 10 (2022), 179–199, <https://doi.org/10.1137/20m1373347>. Preprint version: arXiv:2010.06340 (2020), Section 4 (corollary giving asymptotic confidence intervals for $D_A$), <https://doi.org/10.48550/arXiv.2010.06340>.
