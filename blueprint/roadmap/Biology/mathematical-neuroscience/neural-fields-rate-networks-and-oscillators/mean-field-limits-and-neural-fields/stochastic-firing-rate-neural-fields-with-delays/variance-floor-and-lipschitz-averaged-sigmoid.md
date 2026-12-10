# Variance floor and Lipschitz averaged sigmoid

This page concerns the deterministic moment equations of the stochastic firing-rate neural field. It asks when the variance of the Gaussian solution stays away from zero, and when the averaged sigmoid that drives the equations is Lipschitz along their solutions.

**Setting.** Neural populations sit at locations $r$ of a field $\Gamma$ distributed with density $\lambda$. Here $\theta(r)>0$ is the membrane time constant, $I(r,t)$ the deterministic input, $\Lambda(r,t)$ the additive noise intensity, $J(r,r')$ the synaptic weights, $\sigma(r,r')$ the intensity of the synaptic-weight noise, $\tau(r,r')\ge 0$ the propagation delays with largest delay $\tau=\sup_{r,r'}\tau(r,r')$, and $S(r,\cdot)$ a bounded, uniformly Lipschitz sigmoid with derivative $\partial_xS(r,x)$ in its second variable. The averaged sigmoid

$$
f(r,\mu,v)=\int_{\mathbb{R}} S\big(r,\,x\sqrt{v}+\mu\big)\,\frac{e^{-x^2/2}}{\sqrt{2\pi}}\,dx
$$

is the expectation of $S(r,X)$ for a Gaussian variable $X$ with mean $\mu$ and variance $v$. The mean $\mu(r,t)$ and the variance $v(r,t)$ of the Gaussian solution of the mean-field equation solve the moment system of [Moment equations of the Gaussian firing-rate mean field](moment-equations-of-the-gaussian-firing-rate-mean-field.md)

$$
\begin{aligned}
\partial_t\mu(r,t)&=-\frac{\mu(r,t)}{\theta(r)}+\int_\Gamma J(r,r')\,f\big(r',\mu(r',t-\tau(r,r')),v(r',t-\tau(r,r'))\big)\lambda(r')\,dr'+I(r,t),\\
\partial_t v(r,t)&=-\frac{2\,v(r,t)}{\theta(r)}+\Big(\int_\Gamma \sigma(r,r')\,f\big(r',\mu(r',t-\tau(r,r')),v(r',t-\tau(r,r'))\big)\lambda(r')\,dr'\Big)^2+\Lambda(r,t)^2,
\end{aligned}
$$

from initial data $\mu,v$ given on $[-\tau,0]$. In what follows, $\Lambda_0$ and $v_0$ are positive constants. The map $(\mu,v)\mapsto f(r,\mu,v)$ is *uniformly Lipschitz on the trajectories* when it is Lipschitz, with one constant for all $r$, on the values of $(\mu,v)$ that solutions reach.

**Lemma.** If $\partial_xS(r,x)$ is uniformly bounded, $\Lambda(r,t)^2\ge\Lambda_0^2>0$ for all $(r,t)$, and the initial variance satisfies $v(r,t)\ge v_0>0$ on $[-\tau,0]$, then $v(r,t)\ge\min(v_0,\Lambda_0^2\theta_m/2)$ along solutions, where $\theta_m>0$ is a lower bound of $\theta$, and $(\mu,v)\mapsto f(r,\mu,v)$ is uniformly Lipschitz on the trajectories.

## Sources

- Jonathan Touboul, "Mean-field equations for stochastic firing-rate neural fields with delays: Derivation and noise-induced transitions", *Physica D: Nonlinear Phenomena* 241 (2012), 1223–1244, <https://doi.org/10.1016/j.physd.2012.03.010>. Preprint version: arXiv:1108.2407 (2011), <https://doi.org/10.48550/arXiv.1108.2407>. Appendix C, Lemma 7.
