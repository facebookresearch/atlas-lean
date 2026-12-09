# Well-posedness of the P-population moment system

This page concerns a stochastic firing-rate network made of finitely many neural populations with delayed interactions. It asks whether the deterministic delay equations for the mean and the variance of the network's Gaussian mean-field solution have exactly one solution.

**Setting.** There are $P$ populations at locations $r_1,\dots,r_P$ of a field $\Gamma$. Population $\alpha$ has membrane time constant $\theta_\alpha=\theta(r_\alpha)>0$, deterministic input $I(r_\alpha,t)$ and additive noise intensity $\Lambda(r_\alpha,t)$. The synaptic weight, the intensity of the synaptic-weight noise and the propagation delay from population $\beta$ to population $\alpha$ are $J_{\alpha\beta}$, $\sigma_{\alpha\beta}$ and $\tau_{\alpha\beta}\ge0$, and $\tau=\max_{\alpha,\beta}\tau_{\alpha\beta}$ is the largest delay. Each $S(r,\cdot)$ is a bounded, uniformly Lipschitz sigmoid, and

$$
f(r,\mu,v)=\int_{\mathbb{R}} S\big(r,\,x\sqrt{v}+\mu\big)\,\frac{e^{-x^2/2}}{\sqrt{2\pi}}\,dx ,\qquad f_\beta(\mu,v)=f(r_\beta,\mu,v),
$$

is the expectation of $S(r,X)$ for a Gaussian variable $X$ with mean $\mu$ and variance $v$. The function $f$ is *uniformly Lipschitz* when $(\mu,v)\mapsto f(r,\mu,v)$ is Lipschitz with one constant for all $r$. The moment system for the means $\mu_\alpha(t)$ and the variances $v_\alpha(t)$ is

$$
\begin{aligned}
\dot\mu_\alpha(t)&=-\frac{\mu_\alpha(t)}{\theta_\alpha}+\sum_{\beta=1}^P J_{\alpha\beta}\,f_\beta\big(\mu_\beta(t-\tau_{\alpha\beta}),v_\beta(t-\tau_{\alpha\beta})\big)+I(r_\alpha,t),\\
\dot v_\alpha(t)&=-\frac{2\,v_\alpha(t)}{\theta_\alpha}+\sum_{\beta=1}^P \sigma_{\alpha\beta}^2\,f_\beta^2\big(\mu_\beta(t-\tau_{\alpha\beta}),v_\beta(t-\tau_{\alpha\beta})\big)+\Lambda(r_\alpha,t)^2,
\end{aligned}
$$

for $\alpha=1,\dots,P$. Initial data are continuous functions $\mu_\alpha,v_\alpha$ on $[-\tau,0]$.

**Theorem.** For $P$ populations, with $t\mapsto I(r_\alpha,t)$ and $t\mapsto\Lambda(r_\alpha,t)$ continuous and $f$ uniformly Lipschitz, the moment system has a unique solution from continuous initial data on $[-\tau,0]$.

## Remark (not part of the theorem)

The source proves this theorem by a Picard contraction for the variance equation with weight-noise term $\sum_\beta\sigma_{\alpha\beta}^2f_\beta^2$. A weight noise carried by a single Brownian motion instead gives the term $\big(\sum_\beta\sigma_{\alpha\beta}f_\beta\big)^2$. That term is also bounded and Lipschitz in $(\mu,v)$ whenever $f$ is, so the same contraction argument applies to it, but the source does not state this variant.

## Sources

- Jonathan Touboul, "Mean-field equations for stochastic firing-rate neural fields with delays: Derivation and noise-induced transitions", *Physica D: Nonlinear Phenomena* 241 (2012), 1223–1244, <https://doi.org/10.1016/j.physd.2012.03.010>. Preprint version: arXiv:1108.2407 (2011), <https://doi.org/10.48550/arXiv.1108.2407>. Appendix C, Theorem 8.
