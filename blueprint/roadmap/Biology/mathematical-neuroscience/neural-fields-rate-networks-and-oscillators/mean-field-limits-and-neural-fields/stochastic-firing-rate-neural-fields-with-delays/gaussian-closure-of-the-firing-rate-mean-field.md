# Gaussian closure of the firing-rate mean field

This page concerns the mean-field limit of a spatially extended network of noisy Wilson–Cowan firing-rate neurons with delayed, noisy synaptic interactions. It asks what the law of a typical neuron's voltage is, and how the expected firing rate depends on that law.

**Model.** Neural populations sit at locations $r$ of a field $\Gamma$ distributed with density $\lambda$. In the mean-field (propagation-of-chaos) limit of a network of noisy Wilson–Cowan firing-rate neurons with delayed interactions, the voltage $\bar V_t(r)$ of a typical neuron at $r$ solves the McKean–Vlasov delay SDE

$$
d\bar V_t(r)=\Big(-\frac{\bar V_t(r)}{\theta(r)}+I(r,t)+\int_\Gamma J(r,r')\,\mathbb{E}\big[S(r',\bar V_{t-\tau(r,r')}(r'))\big]\lambda(r')\,dr'\Big)dt
+\Lambda(r,t)\,dW_t+\int_\Gamma \sigma(r,r')\,\mathbb{E}\big[S(r',\bar V_{t-\tau(r,r')}(r'))\big]\lambda(r')\,dr'\,dB_t ,
$$

where $\theta(r)>0$ is the membrane time constant, $I$ the deterministic input, $\Lambda$ the additive noise intensity, $J$ the synaptic weights, $\sigma$ the intensity of the synaptic-weight noise, $\tau(r,r')\ge 0$ the propagation delays, $S(r,\cdot)$ a bounded, uniformly Lipschitz sigmoid, and $W,B$ independent standard Brownian motions. The largest delay is $\tau=\sup_{r,r'}\tau(r,r')$. The equation starts from an initial process $(V^0_t(r))_{t\in[-\tau,0]}$, $r\in\Gamma$, and $V_t(r)$ denotes its solution. The initial process is *chaotic* when its values at distinct locations are independent, and it is *Gaussian* when all its finite-dimensional laws are Gaussian.

**Theorem.** If the initial condition $(V^0_t(r))_{t\in[-\tau,0]}$ is a Gaussian chaotic process, the solution of the mean-field equation is Gaussian for all $t\ge 0$. Writing $\mu(r,t)$ for its mean and $v(r,t)$ for its variance, $\mathbb{E}[S(r,V_t(r))]=f(r,\mu(r,t),v(r,t))$ with

$$
f(r,\mu,v)=\int_{\mathbb{R}} S\big(r,\,x\sqrt{v}+\mu\big)\,\frac{e^{-x^2/2}}{\sqrt{2\pi}}\,dx .
$$

## Proof sketch

The drift is linear in $\bar V$ and the interaction terms depend only on the law of the solution, so the variation-of-constants formula writes $\bar V_t(r)$ as $e^{-t/\theta(r)}V^0_0(r)$ plus a deterministic integral plus Wiener integrals of deterministic integrands against $W$ and $B$; such a process is Gaussian. Covariances between distinct locations vanish, so $(\mu,v)$ characterize the whole law.

## Sources

- Jonathan Touboul, "Mean-field equations for stochastic firing-rate neural fields with delays: Derivation and noise-induced transitions", *Physica D: Nonlinear Phenomena* 241 (2012), 1223–1244, <https://doi.org/10.1016/j.physd.2012.03.010>. Preprint version: arXiv:1108.2407 (2011), <https://doi.org/10.48550/arXiv.1108.2407>. Theorem 3, Section 2.3.
