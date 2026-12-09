# Moment equations of the Gaussian firing-rate mean field

This page concerns the mean-field limit of a spatially extended network of noisy Wilson–Cowan firing-rate neurons with delayed, noisy synaptic interactions. It asks which deterministic equations the mean and the variance of the Gaussian mean-field solution satisfy.

**Model.** Neural populations sit at locations $r$ of a field $\Gamma$ distributed with density $\lambda$. In the mean-field (propagation-of-chaos) limit of a network of noisy Wilson–Cowan firing-rate neurons with delayed interactions, the voltage $\bar V_t(r)$ of a typical neuron at $r$ solves the McKean–Vlasov delay SDE

$$
d\bar V_t(r)=\Big(-\frac{\bar V_t(r)}{\theta(r)}+I(r,t)+\int_\Gamma J(r,r')\,\mathbb{E}\big[S(r',\bar V_{t-\tau(r,r')}(r'))\big]\lambda(r')\,dr'\Big)dt
+\Lambda(r,t)\,dW_t+\int_\Gamma \sigma(r,r')\,\mathbb{E}\big[S(r',\bar V_{t-\tau(r,r')}(r'))\big]\lambda(r')\,dr'\,dB_t ,
$$

where $\theta(r)>0$ is the membrane time constant, $I$ the deterministic input, $\Lambda$ the additive noise intensity, $J$ the synaptic weights, $\sigma$ the intensity of the synaptic-weight noise, $\tau(r,r')\ge 0$ the propagation delays, $S(r,\cdot)$ a bounded, uniformly Lipschitz sigmoid, and $W,B$ independent standard Brownian motions. The largest delay is $\tau=\sup_{r,r'}\tau(r,r')$. The equation starts from an initial process $(V^0_t(r))_{t\in[-\tau,0]}$, $r\in\Gamma$, and $V_t(r)$ denotes its solution. The initial process is *chaotic* when its values at distinct locations are independent, and it is *Gaussian* when all its finite-dimensional laws are Gaussian.

For a Gaussian chaotic initial condition the solution is Gaussian, with mean $\mu(r,t)$ and variance $v(r,t)$, and $\mathbb{E}[S(r,V_t(r))]=f(r,\mu(r,t),v(r,t))$ with the averaged sigmoid

$$
f(r,\mu,v)=\int_{\mathbb{R}} S\big(r,\,x\sqrt{v}+\mu\big)\,\frac{e^{-x^2/2}}{\sqrt{2\pi}}\,dx
$$

([Gaussian closure of the firing-rate mean field](gaussian-closure-of-the-firing-rate-mean-field.md)).

**Theorem.** If the initial condition $(V^0_t(r))_{t\in[-\tau,0]}$ is a Gaussian chaotic process, then the mean $\mu$ and the variance $v$ of the solution of the mean-field equation solve the closed system of delayed integro-differential equations

$$
\begin{aligned}
\partial_t\mu(r,t)&=-\frac{\mu(r,t)}{\theta(r)}+\int_\Gamma J(r,r')\,f\big(r',\mu(r',t-\tau(r,r')),v(r',t-\tau(r,r'))\big)\lambda(r')\,dr'+I(r,t),\\
\partial_t v(r,t)&=-\frac{2\,v(r,t)}{\theta(r)}+\Big(\int_\Gamma \sigma(r,r')\,f\big(r',\mu(r',t-\tau(r,r')),v(r',t-\tau(r,r'))\big)\lambda(r')\,dr'\Big)^2+\Lambda(r,t)^2.
\end{aligned}
$$

with initial data $\mu(r,t)=\mathbb{E}[V^0_t(r)]$ and $v(r,t)=\mathbb{E}[(V^0_t(r)-\mu(r,t))^2]$ for $t\in[-\tau,0]$ and $r\in\Gamma$. For finitely many populations $\alpha,\beta=1,\dots,P$ the integrals become the sums $\sum_\beta J_{\alpha\beta}f_\beta$ and $\big(\sum_\beta\sigma_{\alpha\beta}f_\beta\big)^2$.

## Depends on

- [Gaussian closure of the firing-rate mean field](gaussian-closure-of-the-firing-rate-mean-field.md)

## Proof sketch

The variation-of-constants formula writes $\bar V_t(r)$ as $e^{-t/\theta(r)}V^0_0(r)$ plus a deterministic integral plus Wiener integrals of deterministic integrands against $W$ and $B$. Taking the mean gives the first equation. Taking the variance with the Itô isometry for the two independent stochastic integrals, whose integrands are $\Lambda$ and $\int_\Gamma\sigma f\lambda\,dr'$, gives the second: the weight noise enters through the single Brownian motion $B$, so its contribution is the square of its total coefficient.

## Remarks

The source's Theorem 3 (arXiv:1108.2407v4, Section 2.3, p. 10) states the system with a different weight-noise term in the variance equation:

> $$\left\{ \begin{aligned} \frac{\partial \mu}{\partial t}(r,t) &= -\frac{1}{\theta(r)} \mu(r,t) + \int_{\Gamma} J(r,r') f(r, \mu(r', t - \tau(r, r')), v(r', t - \tau(r, r'))) \lambda(r') dr' + I(r,t) \\ \frac{\partial v}{\partial t}(r,t) &= -\frac{2}{\theta(r)} v(r,t) + \int_{\Gamma} \sigma(r, r')^2 f(r, \mu(r', t - \tau(r, r')), v(r', t - \tau(r, r')))^2 \lambda(r')^2 dr' + \Lambda^2(r,t) \end{aligned} \right. \quad (8)$$

## Sources

- Jonathan Touboul, "Mean-field equations for stochastic firing-rate neural fields with delays: Derivation and noise-induced transitions", *Physica D: Nonlinear Phenomena* 241 (2012), 1223–1244, <https://doi.org/10.1016/j.physd.2012.03.010>. Preprint version: arXiv:1108.2407 (2011), <https://doi.org/10.48550/arXiv.1108.2407>. Theorem 3 and its proof, Section 2.3.
