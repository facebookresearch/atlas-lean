# Threshold stability of the Case II fluid limit

This page concerns the long-time behaviour of the reduced Case II fluid limit of a host–vector SIS epidemic with fast vectors. It asks which equilibria the one-dimensional host ODE has and how their stability depends on the basic reproduction number.

**Setting.** A host–vector SIS epidemic has $n$ hosts and about $C_0n$ vectors ($C_0>0$ a constant). In Case II, vectors evolve $\alpha(n)$ times faster than hosts, with $\alpha(n)/\sqrt n\to\infty$ and $\alpha(n)/n\to0$. The limiting rates are $\beta_h$ (infection of susceptible hosts by infected vectors), $\gamma_h$ (host recovery), $\beta_v$ (infection of susceptible vectors by infected hosts, divided by $\alpha(n)$) and $\gamma_v$ (common vector birth and death rate, divided by $\alpha(n)$), all positive. The fluid limit of the fraction of infected hosts is the solution $i_h\in[0,1]$ of

$$\dot i_h=\frac{C_0\beta_h\beta_v\,i_h(1-i_h)}{\beta_vi_h+\gamma_v}-\gamma_hi_h .$$

The disease-free equilibrium $0$ is the state $i_h=0$. The basic reproduction number is $\mathcal R_0=\sqrt{\dfrac{\beta_h}{\gamma_v}\cdot\dfrac{C_0\beta_v}{\gamma_h}}$.

**Theorem.** The Case II limit has the disease-free equilibrium $0$ and the endemic host level

$$i_h^\ast=\frac{C_0\beta_h\beta_v-\gamma_h\gamma_v}{C_0\beta_h\beta_v+\beta_v\gamma_h}.$$

The disease-free equilibrium is globally asymptotically stable for $\mathcal R_0\le1$ (exponentially for $\mathcal R_0<1$) and unstable for $\mathcal R_0>1$, in which case the endemic equilibrium is globally asymptotically stable from any initial condition with positive infection.

## Expansion

Global stability uses Lyapunov-type monotonicity. The endemic level is positive iff $C_0\beta_h\beta_v>\gamma_h\gamma_v$, i.e. $\mathcal R_0>1$.

## Depends on

- [Next-generation basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Case II fluid limit and fast-vector averaging](case-ii-fluid-limit-and-fast-vector-averaging.md)

## Proof depends on

None.

## Sources

- Xin Liu, Anuj Mubayi, Dominik Reinhold, Liu Zhu, "Approximation Methods for Analyzing Multiscale Stochastic Vector-borne Epidemic Models", arXiv:1806.03778: Theorem 3.4. <https://doi.org/10.48550/arXiv.1806.03778> Published version: Mathematical Biosciences 309 (2019) 42–65, <https://doi.org/10.1016/j.mbs.2019.01.003>.
