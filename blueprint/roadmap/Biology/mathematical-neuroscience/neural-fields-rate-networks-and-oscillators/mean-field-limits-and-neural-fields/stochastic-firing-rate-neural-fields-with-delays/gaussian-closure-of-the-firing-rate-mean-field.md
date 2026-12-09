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

## Remark on the moment equations (not part of the theorem)

Taking the mean and the variance of the variation-of-constants representation (Itô isometry for the two independent stochastic integrals, whose integrands are $\Lambda$ and $\int_\Gamma\sigma f\lambda\,dr'$) gives a closed system of delayed integro-differential equations for $(\mu,v)$, with initial data given by the mean and variance of $V^0$ on $[-\tau,0]$:

$$
\begin{aligned}
\partial_t\mu(r,t)&=-\frac{\mu(r,t)}{\theta(r)}+\int_\Gamma J(r,r')\,f\big(r',\mu(r',t-\tau(r,r')),v(r',t-\tau(r,r'))\big)\lambda(r')\,dr'+I(r,t),\\
\partial_t v(r,t)&=-\frac{2\,v(r,t)}{\theta(r)}+\Big(\int_\Gamma \sigma(r,r')\,f\big(r',\mu(r',t-\tau(r,r')),v(r',t-\tau(r,r'))\big)\lambda(r')\,dr'\Big)^2+\Lambda(r,t)^2.
\end{aligned}
$$

The source's Theorem 3 prints the weight-noise term of the variance equation as $\int_\Gamma\sigma^2f^2\lambda^2\,dr'$, the variance of a noise that is independent across source locations $r'$. That term does not match the single Brownian motion $B$ of the mean-field equation above. For example, take $\Gamma=[0,1]$, $\lambda\equiv1$, $\sigma(r,r')=2r'$, $J=I=\Lambda=\tau=0$, $\theta=1$, $S=\Phi$ (where $\Phi(x)=\int_{-\infty}^x e^{-u^2/2}\,du/\sqrt{2\pi}$ is the standard Gaussian distribution function) and $V^0\equiv0$. Then $d\bar V=-\bar V\,dt+\tfrac12dB_t$ has $v(t)=(1-e^{-2t})/8$, while the printed term gives $(1-e^{-2t})/6$. The theorem above therefore covers only Gaussianity and the expectation formula, and the moment equations await a source that states the squared-integral form.

## Sources

- Jonathan Touboul, "Mean-field equations for stochastic firing-rate neural fields with delays: Derivation and noise-induced transitions", *Physica D: Nonlinear Phenomena* 241 (2012), 1223–1244, <https://doi.org/10.1016/j.physd.2012.03.010>. Preprint version: arXiv:1108.2407 (2011), <https://doi.org/10.48550/arXiv.1108.2407>. Theorem 3, Section 2.3.
