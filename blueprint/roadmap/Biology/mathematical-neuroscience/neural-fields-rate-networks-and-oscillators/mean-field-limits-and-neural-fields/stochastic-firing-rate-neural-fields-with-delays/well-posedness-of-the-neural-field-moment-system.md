# Well-posedness of the neural-field moment system

This page concerns the deterministic delayed integro-differential equations for the mean and the variance of the Gaussian mean-field solution of a stochastic firing-rate neural field. It asks under which conditions these equations have exactly one solution in a space of square-integrable fields.

**Setting.** Neural populations sit at locations $r$ of a field $\Gamma$ distributed with density $\lambda$. Here $\theta(r)>0$ is the membrane time constant, $I(r,t)$ the deterministic input, $\Lambda(r,t)$ the additive noise intensity, $J(r,r')$ the synaptic weights, $\sigma(r,r')$ the intensity of the synaptic-weight noise, $\tau(r,r')\ge 0$ the propagation delays with largest delay $\tau=\sup_{r,r'}\tau(r,r')$, and $S(r,\cdot)$ a bounded, uniformly Lipschitz sigmoid with derivative $\partial_xS(r,x)$ in its second variable. The averaged sigmoid

$$
f(r,\mu,v)=\int_{\mathbb{R}} S\big(r,\,x\sqrt{v}+\mu\big)\,\frac{e^{-x^2/2}}{\sqrt{2\pi}}\,dx
$$

is the expectation of $S(r,X)$ for a Gaussian variable $X$ with mean $\mu$ and variance $v$. Writing $f$ below for $f\big(r',\mu(r',t-\tau(r,r')),v(r',t-\tau(r,r'))\big)$, the moment system for $\mu(r,t)$ and $v(r,t)$ is

$$
\begin{aligned}
\partial_t\mu(r,t)&=-\frac{\mu(r,t)}{\theta(r)}+\int_\Gamma J(r,r')\,f\,\lambda(r')\,dr'+I(r,t),\\
\partial_t v(r,t)&=-\frac{2\,v(r,t)}{\theta(r)}+\int_\Gamma \sigma(r,r')^2\,f^2\,\lambda(r')^2\,dr'+\Lambda(r,t)^2 .
\end{aligned}
$$

$L^2(\Gamma)$ and $L^2(\Gamma^2)$ denote the square-integrable real functions on $\Gamma$ and on $\Gamma\times\Gamma$, and $L^2(\Gamma,\mathbb R^2)$ the square-integrable maps from $\Gamma$ to $\mathbb R^2$. $C([a,b],E)$ denotes the continuous maps from $[a,b]$ to $E$. Finally, $T>0$ is a time horizon, $A$ is a constant, and $\Lambda_0$ and $v_0$ are positive constants.

**Theorem.** If $\partial_xS(r,x)$ is uniformly bounded, $\Lambda(r,t)^2\ge\Lambda_0^2>0$ for all $(r,t)$, $\lambda\le A$, $J$ and $\sigma^2$ belong to $L^2(\Gamma^2)$, $t\mapsto I(\cdot,t)$ is bounded and continuous into $L^2(\Gamma)$ and $t\mapsto\Lambda^2(\cdot,t)$ is continuous into $L^2(\Gamma)$, then for initial data $\mu,v\in C([-\tau,0],L^2(\Gamma))$ with $v\ge v_0$ there is a unique solution in $C([-\tau,T],L^2(\Gamma,\mathbb R^2))$ of the moment system.

## Remark (not part of the theorem)

The source proves this theorem by a Picard contraction for the variance equation with weight-noise term $\int_\Gamma\sigma^2f^2\lambda^2\,dr'$. A weight noise carried by a single Brownian motion instead gives the term $\big(\int_\Gamma\sigma f\lambda\,dr'\big)^2$. The same contraction argument should carry over when that term is bounded and Lipschitz in $(\mu,v)$, but the source does not state this variant, and its precise hypotheses on $\sigma$, $\lambda$ and $\Gamma$ are left open here.

## Sources

- Jonathan Touboul, "Mean-field equations for stochastic firing-rate neural fields with delays: Derivation and noise-induced transitions", *Physica D: Nonlinear Phenomena* 241 (2012), 1223–1244, <https://doi.org/10.1016/j.physd.2012.03.010>. Preprint version: arXiv:1108.2407 (2011), <https://doi.org/10.48550/arXiv.1108.2407>. Appendix C, Theorem 9.
