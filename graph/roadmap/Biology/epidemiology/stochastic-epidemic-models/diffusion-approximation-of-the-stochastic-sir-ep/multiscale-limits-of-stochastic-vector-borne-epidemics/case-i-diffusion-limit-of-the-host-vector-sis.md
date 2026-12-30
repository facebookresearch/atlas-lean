# Case I diffusion limit of the host–vector SIS

This page concerns the fluctuations of a stochastic host–vector SIS epidemic around its Case I fluid limit, when hosts and vectors evolve on the same time scale. It asks what process the $\sqrt n$-scaled deviations of the host and vector fractions converge to.

**Model.** A population of $n$ hosts and about $C_0n$ vectors ($C_0>0$ a constant) evolves as a continuous-time Markov chain: infected hosts $I_h$ recover (back to susceptible) at rate $\gamma_h^n$; susceptible hosts are infected by infected vectors at rate $\beta_h^n$ per vector-density unit; susceptible vectors are infected by infected hosts at rate $\beta_v^n$; vectors are born susceptible and die at the common rate $\gamma_v^n$. Here $I_h$, $S_v$, $I_v$ are the numbers of infected hosts, susceptible vectors and infected vectors. Write $\bar I^n_h=I_h/n$, $\bar I^n_v=I_v/n$, $\bar S^n_v=S_v/n$.

**Scaling.** *Case I* (same time scale): $\beta_h^n\to\beta_h$, $\gamma_h^n\to\gamma_h$, $\beta_v^n\to\beta_v$, $\gamma_v^n\to\gamma_v$, for positive constants $\beta_h,\gamma_h,\beta_v,\gamma_v$. The rates converge at rate $\sqrt n$ when $\sqrt n(\beta_h^n-\beta_h)\to\hat\beta_h$, $\sqrt n(\gamma_h^n-\gamma_h)\to\hat\gamma_h$, $\sqrt n(\beta_v^n-\beta_v)\to\hat\beta_v$ and $\sqrt n(\gamma_v^n-\gamma_v)\to\hat\gamma_v$ for finite constants $\hat\beta_h,\hat\gamma_h,\hat\beta_v,\hat\gamma_v$.

**Fluctuations.** The fluid limit is $(i_h,s_v,i_v)=(i_h,C_0-i_v,i_v)$, where $\dot i_h=\beta_hi_v(1-i_h)-\gamma_hi_h$ and $\dot i_v=\beta_vi_h(C_0-i_v)-\gamma_vi_v$. The centred and $\sqrt n$-scaled fluctuations are $\hat I^n_h=\sqrt n(\bar I^n_h-i_h)$, $\hat S^n_v=\sqrt n(\bar S^n_v-s_v)$ and $\hat I^n_v=\sqrt n(\bar I^n_v-i_v)$.

**Theorem.** Assume $\sqrt n$-convergence of the rates and convergence in distribution of the centred and $\sqrt n$-scaled initial values $(\hat I^n_h(0),\hat S^n_v(0),\hat I^n_v(0))$ to a limit $(\hat I_h(0),\hat S_v(0),\hat I_v(0))$ with $\hat S_v(0)+\hat I_v(0)=0$. Then the centred and $\sqrt n$-scaled fluctuations converge to the unique solution of a linear SDE driven by Brownian motions, three-dimensional in Case I.

## Depends on

- [Case I fluid limit of the host–vector SIS](case-i-fluid-limit-of-the-host-vector-sis.md)

## Proof depends on

- [Case I fluid limit of the host–vector SIS](case-i-fluid-limit-of-the-host-vector-sis.md)

## Sources

- Xin Liu, Anuj Mubayi, Dominik Reinhold, Liu Zhu, "Approximation Methods for Analyzing Multiscale Stochastic Vector-borne Epidemic Models", arXiv:1806.03778: Section 2 (model, scalings, $\mathcal R_0$), Theorem 3.6. <https://doi.org/10.48550/arXiv.1806.03778> Published version: Mathematical Biosciences 309 (2019) 42–65, <https://doi.org/10.1016/j.mbs.2019.01.003>.
