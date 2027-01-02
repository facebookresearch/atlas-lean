# Neural field mean-field equation is well-posed

This page concerns the stochastic neural field mean-field equation, a delayed integro-differential McKean–Vlasov equation driven by a spatially chaotic Brownian field. It asks whether this equation, started from a random initial history, has a solution, whether the solution is unique and whether its law depends measurably on the location.

**Setting.** Locations $r$ (cortical position or feature, such as preferred orientation) lie in a compact set $\Gamma$, and $\lambda$ is a law on $\Gamma$, the law of the population locations. The function $f(r,t,x)$ governs the intrinsic dynamics of a neuron at location $r$ with state $x\in\mathbb R^d$, $b(r,r',x,z)$ is the interaction of a neuron at location $r'$ in state $z$ on a neuron at location $r$ in state $x$, $\sigma(r)$ is a bounded measurable $d\times m$ matrix modeling the noise level at $r$, and $\tau(r,r')\le\tau$ are space-dependent propagation delays. Assume (H1)–(H5): $f$ and $b$ are uniformly Lipschitz in the state variables, $|b(r,r',x,z)|^2\le\tilde K(1+|x|^2)$, $|f(r,t,x)|^2\le C(1+|x|^2)$ for constants $\tilde K$ and $C$, and all coefficients are regular in the space variables.

A process $(Y(r))_{r\in\Gamma}$ is spatially chaotic when $Y(r)$ and $Y(r')$ are independent for $r\neq r'$. A spatially chaotic Brownian field $(W_t(r))_{t\ge0,\,r\in\Gamma}$ is a spatially chaotic family in which each $W(r)$ is an $m$-dimensional standard Brownian motion. The *stochastic neural field mean-field equation* is

$$d\bar X_t(r)=f(r,t,\bar X_t(r))\,dt+\sigma(r)\,dW_t(r)+\int_\Gamma\mathbb E_{\bar Z}\big[b\big(r,r',\bar X_t(r),\bar Z_{t-\tau(r,r')}(r')\big)\big]\,d\lambda(r')\,dt,$$

where $\bar Z$ is independent of $\bar X$ and of $W$ and has the same law as $\bar X$, and $\mathbb E_{\bar Z}$ is the expectation over $\bar Z$ only. It is started from $\bar X_t(r)=\zeta^0_t(r)$ for $t\in[-\tau,0]$, where the initial process $(\zeta^0_t(r))_{t\in[-\tau,0],\,r\in\Gamma}$ is square integrable: its law is measurable in $r$ and $\int_\Gamma\mathbb E[\sup_{-\tau\le t\le0}|\zeta^0_t(r)|^2]\,d\lambda(r)<\infty$. Fix a horizon $T>0$. The law of $\bar X_t(r)$ is $m(t,r)$, and it is measurable in $r$ when $r\mapsto m(t,r)(A)$ is Borel measurable on $\Gamma$ for every Borel set $A$.

**Theorem.** For any square-integrable initial process $\zeta^0$, the *stochastic neural field mean-field equation*, driven by a spatially chaotic Brownian field $W_t(r)$, with $\bar Z$ an independent copy of $\bar X$, has a unique solution on $[-\tau,T]$ whose law $m(t,r)$ is measurable in $r$ (the trajectories of a spatially chaotic process are not measurable in $r$).

## Depends on

None.

## Proof depends on

None.

## Sources

- Jonathan Touboul, "Propagation of chaos in neural fields", *The Annals of Applied Probability* 24 (2014), 1298–1328, <https://doi.org/10.1214/13-aap950>. Preprint version: arXiv:1108.2414 (2011), Section 1 (network equations, neural field limit, (H1)–(H5)), Theorem 2, <https://doi.org/10.48550/arXiv.1108.2414>.
