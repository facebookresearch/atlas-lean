# Mean-field convergence rate in neural fields

This page concerns a spatially extended network of stochastic neurons with space-dependent delays in the neural field limit, where the number of populations and their sizes both grow. It asks how fast the trajectory of each neuron approaches a coupled solution of the stochastic neural field mean-field equation at its location.

**Setting.** Neurons are organized in $P(N)$ populations whose locations $r_\gamma$ (cortical position or feature, such as preferred orientation) are drawn i.i.d. from a law $\lambda$ on a compact set $\Gamma$. Population $\gamma$ has $N_\gamma(N)$ neurons, with $\sum_{\gamma=1}^{P(N)}N_\gamma(N)=N$, and $p(j)$ denotes the population of neuron $j$. The state $X^{i,N}\in\mathbb R^d$ of neuron $i$ in population $\alpha=p(i)$, for example the membrane potential of a stochastic firing-rate neuron (source Appendix A.2, which satisfies (H1)–(H5)), solves

$$dX^{i,N}_t=\Big(f(r_\alpha,t,X^{i,N}_t)+\frac1{P(N)}\sum_{\gamma=1}^{P(N)}\sum_{p(j)=\gamma}\frac1{N_\gamma}\,b\big(r_\alpha,r_\gamma,X^{i,N}_t,X^{j,N}_{t-\tau(r_\alpha,r_\gamma)}\big)\Big)dt+\sigma(r_\alpha)\,dW^i_t,$$

with space-dependent propagation delays $\tau(r,r')\le\tau$. Here $f(r,t,x)$ governs the intrinsic dynamics of a neuron at location $r$, $b(r,r',x,z)$ is the interaction of a neuron at location $r'$ in state $z$ on a neuron at location $r$ in state $x$, $\sigma(r)$ is a bounded measurable $d\times m$ matrix modeling the noise level at $r$, and the $W^i$ are independent $m$-dimensional standard Brownian motions. Assume (H1)–(H5): $f$ and $b$ are uniformly Lipschitz in the state variables, $|b(r,r',x,z)|^2\le\tilde K(1+|x|^2)$, $|f(r,t,x)|^2\le C(1+|x|^2)$ for constants $\tilde K$ and $C$, and all coefficients are regular in the space variables. Assume also the *neural field limit*

$$\epsilon(N):=\frac1{P(N)}\sum_{\gamma=1}^{P(N)}\frac1{N_\gamma(N)}\to0 ,$$

which holds, for instance, when populations have comparable sizes and $P(N)=o(N)$.

A process $(Y(r))_{r\in\Gamma}$ is spatially chaotic when $Y(r)$ and $Y(r')$ are independent for $r\neq r'$, and a spatially chaotic Brownian field $W_t(r)$ is a spatially chaotic family of $m$-dimensional standard Brownian motions. The stochastic neural field mean-field equation is

$$d\bar X_t(r)=f(r,t,\bar X_t(r))\,dt+\sigma(r)\,dW_t(r)+\int_\Gamma\mathbb E_{\bar Z}\big[b\big(r,r',\bar X_t(r),\bar Z_{t-\tau(r,r')}(r')\big)\big]\,d\lambda(r')\,dt,$$

with $\bar Z$ an independent copy of $\bar X$ and $\mathbb E_{\bar Z}$ the expectation over $\bar Z$ only. The network has a unique solution by [Well-posedness of delayed neural field networks](well-posedness-of-delayed-neural-field-networks.md), and the mean-field equation has a unique solution by [Neural field mean-field equation is well-posed](neural-field-mean-field-equation-is-well-posed.md).

Chaotic initial conditions: there is a square-integrable spatially chaotic process $(\zeta^0_t(r))_{t\in[-\tau,0],\,r\in\Gamma}$ ($\zeta^0(r)$ and $\zeta^0(r')$ independent for $r\neq r'$, and $\int_\Gamma\mathbb E[\sup_{-\tau\le t\le0}|\zeta^0_t(r)|^2]\,d\lambda(r)<\infty$) such that the initial conditions of distinct neurons are independent and neuron $i$ of population $\alpha$ starts from $\zeta^i$ with the law of $\zeta^0(r_\alpha)$. Let $\bar X^i$ be the solution of the mean-field equation driven by a spatially chaotic Brownian field equal to $W^i$ at $r_\alpha$ and started from a spatially chaotic initial condition distributed as $\zeta^0$ and equal to $\zeta^i$ at $r_\alpha$ (the source's coupling). $\mathbb E$ is the expectation over the noise and the initial conditions for given locations.

**Theorem.** Assume (H1)–(H5), the neural field limit and chaotic initial conditions. Then each neuron $i$ of population $\alpha$ satisfies

$$\mathcal E\Big(\mathbb E\Big[\sup_{-\tau\le s\le T}\big|X^{i,N}_s-\bar X^i_s(r_\alpha)\big|^2\Big]\Big)=O\Big(\epsilon(N)+\frac1{P(N)}\Big),$$

where $\mathcal E$ is the expectation over the locations.

## Remarks

The source's claims beyond the statement above. The source's May 2016 update clarifies that an extension suggestion in its Appendix B was erroneous in its original form (Update note).

## Depends on

- [Well-posedness of delayed neural field networks](well-posedness-of-delayed-neural-field-networks.md)
- [Neural field mean-field equation is well-posed](neural-field-mean-field-equation-is-well-posed.md)

## Proof depends on

None.

## Sources

- Jonathan Touboul, "Propagation of chaos in neural fields", *The Annals of Applied Probability* 24 (2014), 1298–1328, <https://doi.org/10.1214/13-aap950>. Preprint version: arXiv:1108.2414 (2011), Section 1 (network equations, neural field limit, (H1)–(H5)), Theorem 3, <https://doi.org/10.48550/arXiv.1108.2414>.
