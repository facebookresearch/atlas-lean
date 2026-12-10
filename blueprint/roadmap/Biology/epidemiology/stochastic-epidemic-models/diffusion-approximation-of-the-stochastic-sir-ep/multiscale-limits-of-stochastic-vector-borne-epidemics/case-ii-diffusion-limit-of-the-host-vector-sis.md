# Case II diffusion limit of the host–vector SIS

This page concerns the fluctuations of the host fraction of a stochastic host–vector SIS epidemic around its reduced Case II fluid limit, when vectors evolve much faster than hosts. It asks what process the $\sqrt n$-scaled host deviations converge to.

**Model.** A population of $n$ hosts and about $C_0n$ vectors ($C_0>0$ a constant) evolves as a continuous-time Markov chain: infected hosts $I_h$ recover (back to susceptible) at rate $\gamma_h^n$; susceptible hosts are infected by infected vectors at rate $\beta_h^n$ per vector-density unit; susceptible vectors are infected by infected hosts at rate $\beta_v^n$; vectors are born susceptible and die at the common rate $\gamma_v^n$. Here $I_h$ is the number of infected hosts, and $\bar I^n_h=I_h/n$.

**Scaling.** *Case II* (fast vectors): $\beta_h^n\to\beta_h$, $\gamma_h^n\to\gamma_h$, but $\beta_v^n/\alpha(n)\to\beta_v$, $\gamma_v^n/\alpha(n)\to\gamma_v$, for positive constants $\beta_h,\gamma_h,\beta_v,\gamma_v$ and a scaling function $\alpha(n)$ with $\alpha(n)/\sqrt n\to\infty$, $\alpha(n)/n\to0$. The rates converge at rate $\sqrt n$ when $\sqrt n(\beta_h^n-\beta_h)\to\hat\beta_h$, $\sqrt n(\gamma_h^n-\gamma_h)\to\hat\gamma_h$, $\sqrt n(\beta_v^n/\alpha(n)-\beta_v)\to\hat\beta_v$ and $\sqrt n(\gamma_v^n/\alpha(n)-\gamma_v)\to\hat\gamma_v$ for finite constants $\hat\beta_h,\hat\gamma_h,\hat\beta_v,\hat\gamma_v$.

**Fluctuations.** The reduced ODE is $\dot i_h=\frac{C_0\beta_h\beta_v\,i_h(1-i_h)}{\beta_vi_h+\gamma_v}-\gamma_hi_h$, whose solution $i_h$ is the fluid limit of $\bar I^n_h$. The centred and $\sqrt n$-scaled fluctuations are $\hat I^n_h=\sqrt n(\bar I^n_h-i_h)$.

**Theorem.** Assume $\sqrt n$-convergence of the rates and convergence in distribution of the centred and $\sqrt n$-scaled initial value $\hat I^n_h(0)$. Then the centred and $\sqrt n$-scaled fluctuations $\hat I^n_h$ converge to the unique solution of a one-dimensional linear SDE driven by a Brownian motion, with drift linearized along the reduced ODE and diffusion coefficient $\sqrt{\beta_hi_v^\ast(t)(1-i_h(t))+\gamma_hi_h(t)}$, where $i_v^\ast(t)=\frac{C_0\beta_vi_h(t)}{\beta_vi_h(t)+\gamma_v}$.

## Expansion

The condition $\alpha(n)\gg\sqrt n$ suppresses vector noise at the diffusion scale.

## Depends on

- [Case II fluid limit and fast-vector averaging](case-ii-fluid-limit-and-fast-vector-averaging.md)

## Proof depends on

- [Case II fluid limit and fast-vector averaging](case-ii-fluid-limit-and-fast-vector-averaging.md)

## Sources

- Xin Liu, Anuj Mubayi, Dominik Reinhold, Liu Zhu, "Approximation Methods for Analyzing Multiscale Stochastic Vector-borne Epidemic Models", arXiv:1806.03778: Theorem 3.7. <https://doi.org/10.48550/arXiv.1806.03778> Published version: Mathematical Biosciences 309 (2019) 42–65, <https://doi.org/10.1016/j.mbs.2019.01.003>.
