# Well-posedness of delayed neural field networks

This page concerns a finite network of stochastic neurons grouped in populations at random locations of the cortex or of a feature space, coupled with space-dependent propagation delays. It asks whether the network equations, started from a random initial history, have a solution and whether this solution is unique.

**Setting.** Neurons are organized in $P(N)$ populations whose locations $r_\gamma$ (cortical position or feature, such as preferred orientation) are drawn i.i.d. from a law $\lambda$ on a compact set $\Gamma$. Population $\gamma$ has $N_\gamma(N)$ neurons, with $\sum_{\gamma=1}^{P(N)}N_\gamma(N)=N$, and $p(j)$ denotes the population of neuron $j$. The state $X^{i,N}\in\mathbb R^d$ of neuron $i$ in population $\alpha=p(i)$, for example the membrane potential of a stochastic firing-rate neuron (source Appendix A.2, which satisfies (H1)–(H5)), solves

$$dX^{i,N}_t=\Big(f(r_\alpha,t,X^{i,N}_t)+\frac1{P(N)}\sum_{\gamma=1}^{P(N)}\sum_{p(j)=\gamma}\frac1{N_\gamma}\,b\big(r_\alpha,r_\gamma,X^{i,N}_t,X^{j,N}_{t-\tau(r_\alpha,r_\gamma)}\big)\Big)dt+\sigma(r_\alpha)\,dW^i_t,$$

with space-dependent propagation delays $\tau(r,r')\le\tau$. Here $f(r,t,x)$ governs the intrinsic dynamics of a neuron at location $r$, $b(r,r',x,z)$ is the interaction of a neuron at location $r'$ in state $z$ on a neuron at location $r$ in state $x$, $\sigma(r)$ is a bounded measurable $d\times m$ matrix modeling the noise level at $r$, and the $W^i$ are independent $m$-dimensional standard Brownian motions. Because of the delays, the network starts from an initial process $(X^{i,N}_t)_{t\in[-\tau,0]}$, which is square integrable when $\mathbb E[\sup_{-\tau\le t\le0}|X^{i,N}_t|^2]<\infty$ for every neuron $i$. Assume (H1)–(H5): $f$ and $b$ are uniformly Lipschitz in the state variables, $|b(r,r',x,z)|^2\le\tilde K(1+|x|^2)$, $|f(r,t,x)|^2\le C(1+|x|^2)$ for constants $\tilde K$ and $C$, and all coefficients are regular in the space variables.

**Proposition.** For any square-integrable initial process, the network has a unique global strong solution.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jonathan Touboul, "Propagation of chaos in neural fields", *The Annals of Applied Probability* 24 (2014), 1298–1328, <https://doi.org/10.1214/13-aap950>. Preprint version: arXiv:1108.2414 (2011), Section 1 (network equations, neural field limit, (H1)–(H5)), Proposition 1, <https://doi.org/10.48550/arXiv.1108.2414>.
