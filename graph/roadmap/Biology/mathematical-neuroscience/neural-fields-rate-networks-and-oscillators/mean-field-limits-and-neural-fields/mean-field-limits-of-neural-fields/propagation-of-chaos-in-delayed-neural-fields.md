# Propagation of chaos in delayed neural fields

This page concerns a spatially extended network of stochastic neurons with space-dependent delays in the neural field limit. It asks how a fixed finite set of neurons behaves jointly as the network grows: whether the neurons become independent and which law each of them follows.

**Setting.** Neurons are organized in $P(N)$ populations whose locations $r_\gamma$ (cortical position or feature, such as preferred orientation) are drawn i.i.d. from a law $\lambda$ on a compact set $\Gamma$. Population $\gamma$ has $N_\gamma(N)$ neurons, with $\sum_{\gamma=1}^{P(N)}N_\gamma(N)=N$, and $p(j)$ denotes the population of neuron $j$. The state $X^{i,N}\in\mathbb R^d$ of neuron $i$ in population $\alpha=p(i)$, for example the membrane potential of a stochastic firing-rate neuron (source Appendix A.2, which satisfies (H1)–(H5)), solves

$$dX^{i,N}_t=\Big(f(r_\alpha,t,X^{i,N}_t)+\frac1{P(N)}\sum_{\gamma=1}^{P(N)}\sum_{p(j)=\gamma}\frac1{N_\gamma}\,b\big(r_\alpha,r_\gamma,X^{i,N}_t,X^{j,N}_{t-\tau(r_\alpha,r_\gamma)}\big)\Big)dt+\sigma(r_\alpha)\,dW^i_t,$$

with space-dependent propagation delays $\tau(r,r')\le\tau$. Here $f(r,t,x)$ governs the intrinsic dynamics of a neuron at location $r$, $b(r,r',x,z)$ is the interaction of a neuron at location $r'$ in state $z$ on a neuron at location $r$ in state $x$, $\sigma(r)$ is a bounded measurable $d\times m$ matrix modeling the noise level at $r$, and the $W^i$ are independent $m$-dimensional standard Brownian motions. Assume (H1)–(H5): $f$ and $b$ are uniformly Lipschitz in the state variables, $|b(r,r',x,z)|^2\le\tilde K(1+|x|^2)$, $|f(r,t,x)|^2\le C(1+|x|^2)$ for constants $\tilde K$ and $C$, and all coefficients are regular in the space variables. Assume also the *neural field limit*, in which both the number of neurons and the number of populations tend to infinity: $P(N)\to\infty$ as $N\to\infty$, and

$$\epsilon(N):=\frac1{P(N)}\sum_{\gamma=1}^{P(N)}\frac1{N_\gamma(N)}\to0 ,$$

which holds, for instance, when populations have comparable sizes, $P(N)\to\infty$ and $P(N)=o(N)$.

A process $(Y(r))_{r\in\Gamma}$ is spatially chaotic when $Y(r)$ and $Y(r')$ are independent for $r\neq r'$, and a spatially chaotic Brownian field $W_t(r)$ is a spatially chaotic family of $m$-dimensional standard Brownian motions. The stochastic neural field mean-field equation is

$$d\bar X_t(r)=f(r,t,\bar X_t(r))\,dt+\sigma(r)\,dW_t(r)+\int_\Gamma\mathbb E_{\bar Z}\big[b\big(r,r',\bar X_t(r),\bar Z_{t-\tau(r,r')}(r')\big)\big]\,d\lambda(r')\,dt,$$

with $\bar Z$ an independent copy of $\bar X$ and $\mathbb E_{\bar Z}$ the expectation over $\bar Z$ only. The network has a unique solution by [Well-posedness of delayed neural field networks](well-posedness-of-delayed-neural-field-networks.md), and the mean-field equation has a unique solution by [Neural field mean-field equation is well-posed](neural-field-mean-field-equation-is-well-posed.md).

Chaotic initial conditions: there is a square-integrable spatially chaotic process $(\zeta^0_t(r))_{t\in[-\tau,0],\,r\in\Gamma}$ ($\zeta^0(r)$ and $\zeta^0(r')$ independent for $r\neq r'$, and $\int_\Gamma\mathbb E[\sup_{-\tau\le t\le0}|\zeta^0_t(r)|^2]\,d\lambda(r)<\infty$) such that the initial conditions of distinct neurons are independent and neuron $i$ of population $\alpha$ starts from $\zeta^i$ with the law of $\zeta^0(r_\alpha)$. Let $m(r)$ be the law of the path $(\bar X_t(r))_{-\tau\le t\le T}$ of the mean-field solution started from $\zeta^0$, with time marginals $m(t,r)$. The joint law of neurons $i_1,\dots,i_l$ on $[-\tau,T]$ is the law of their paths $(X^{i_1,N}_t,\dots,X^{i_l,N}_t)_{-\tau\le t\le T}$, its convergence is convergence in law as $N\to\infty$, and $\otimes$ denotes the product of laws.

**Theorem.** Assume (H1)–(H5), the neural field limit (with $P(N)\to\infty$ and $\epsilon(N)\to0$) and chaotic initial conditions. For any fixed distinct neurons $i_1,\dots,i_l$ and almost every realization of the locations, their joint law on $[-\tau,T]$ converges to $m(r_{p(i_1)})\otimes\cdots\otimes m(r_{p(i_l)})$ (propagation of chaos).

## Remarks

The source's claims beyond the statement above. For firing-rate neurons with Gaussian initial conditions, the solutions of the mean-field equations are Gaussian processes, whose mean and covariance satisfy deterministic integro-differential equations (Section 4); these are compatible with the usual Wilson–Cowan system in the zero noise limit, and noise intervenes in them in a nonlinear fashion (Introduction; Section 4).

## Depends on

- [Well-posedness of delayed neural field networks](well-posedness-of-delayed-neural-field-networks.md)
- [Neural field mean-field equation is well-posed](neural-field-mean-field-equation-is-well-posed.md)

## Proof depends on

- [Mean-field convergence rate in neural fields](mean-field-convergence-rate-in-neural-fields.md)

## Sources

- Jonathan Touboul, "Propagation of chaos in neural fields", *The Annals of Applied Probability* 24 (2014), 1298–1328, <https://doi.org/10.1214/13-aap950>. Preprint version: arXiv:1108.2414 (2011), Section 1 (network equations, neural field limit, (H1)–(H5)), Corollary 4, <https://doi.org/10.48550/arXiv.1108.2414>.
