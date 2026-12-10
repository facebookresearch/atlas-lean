# Case I fluid limit of the host–vector SIS

This page concerns the deterministic large-population limit of a stochastic host–vector SIS epidemic in which hosts and vectors evolve on the same time scale (Case I). It asks which ODE system the fractions of infected hosts and of susceptible and infected vectors follow as the host population grows.

**Model.** A population of $n$ hosts and about $C_0n$ vectors ($C_0>0$ a constant) evolves as a continuous-time Markov chain: infected hosts $I_h$ recover (back to susceptible) at rate $\gamma_h^n$; susceptible hosts are infected by infected vectors at rate $\beta_h^n$ per vector-density unit; susceptible vectors are infected by infected hosts at rate $\beta_v^n$; vectors are born susceptible and die at the common rate $\gamma_v^n$. Here $I_h$, $S_v$, $I_v$ are the numbers of infected hosts, susceptible vectors and infected vectors. Write $\bar I^n_h=I_h/n$, $\bar I^n_v=I_v/n$, $\bar S^n_v=S_v/n$.

**Scaling.** *Case I* (same time scale): $\beta_h^n\to\beta_h$, $\gamma_h^n\to\gamma_h$, $\beta_v^n\to\beta_v$, $\gamma_v^n\to\gamma_v$, for positive constants $\beta_h,\gamma_h,\beta_v,\gamma_v$.

**Convergence.** The initial fractions converge in $L^1$ when $\mathbb E\big[|(\bar I^n_h(0),\bar I^n_v(0))-(i_h(0),i_v(0))|\big]\to0$ for constants $0\le i_h(0)\le1$, $0\le i_v(0)\le C_0$. A process $X^n$ converges to $x$ uniformly on compacts in $L^1$ when $\mathbb E\big[\sup_{0\le s\le t}|X^n(s)-x(s)|\big]\to0$ as $n\to\infty$ for every $t\ge0$.

**Theorem.** If initial fractions converge in $L^1$, then $(\bar I^n_h,\bar S^n_v,\bar I^n_v)\to(i_h,C_0-i_v,i_v)$ uniformly on compacts in $L^1$, where, with initial value $(i_h(0),i_v(0))$,

$$\dot i_h=\beta_hi_v(1-i_h)-\gamma_hi_h,\qquad \dot i_v=\beta_vi_h(C_0-i_v)-\gamma_vi_v .$$

## Expansion

The fluid limit follows from the law of large numbers for density-dependent Markov chains (Kurtz).

## Depends on

None.

## Proof depends on

None.

## Sources

- Xin Liu, Anuj Mubayi, Dominik Reinhold, Liu Zhu, "Approximation Methods for Analyzing Multiscale Stochastic Vector-borne Epidemic Models", arXiv:1806.03778: Theorem 3.1. <https://doi.org/10.48550/arXiv.1806.03778> Published version: Mathematical Biosciences 309 (2019) 42–65, <https://doi.org/10.1016/j.mbs.2019.01.003>.
