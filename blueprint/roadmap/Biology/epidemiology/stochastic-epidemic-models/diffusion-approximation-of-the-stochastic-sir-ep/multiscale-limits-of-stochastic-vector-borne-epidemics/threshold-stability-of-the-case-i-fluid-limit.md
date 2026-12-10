# Threshold stability of the Case I fluid limit

This page concerns the long-time behaviour of the Case I fluid limit of a host–vector SIS epidemic. It asks which equilibria the two-dimensional host–vector ODE has and how their stability depends on the basic reproduction number.

**Setting.** A host–vector SIS epidemic has $n$ hosts and about $C_0n$ vectors ($C_0>0$ a constant). In Case I, hosts and vectors evolve on the same time scale. The limiting rates are $\beta_h$ (infection of susceptible hosts by infected vectors), $\gamma_h$ (host recovery), $\beta_v$ (infection of susceptible vectors by infected hosts) and $\gamma_v$ (common vector birth and death rate), all positive. The fluid limit of the fractions of infected hosts and infected vectors is the solution $(i_h,i_v)$, in $[0,1]\times[0,C_0]$, of

$$\dot i_h=\beta_hi_v(1-i_h)-\gamma_hi_h,\qquad \dot i_v=\beta_vi_h(C_0-i_v)-\gamma_vi_v .$$

The disease-free equilibrium $0$ is the state $i_h=i_v=0$. The basic reproduction number is $\mathcal R_0=\sqrt{\dfrac{\beta_h}{\gamma_v}\cdot\dfrac{C_0\beta_v}{\gamma_h}}$.

**Theorem.** The Case I limit has the disease-free equilibrium $0$ and the endemic host level

$$i_h^\ast=\frac{C_0\beta_h\beta_v-\gamma_h\gamma_v}{C_0\beta_h\beta_v+\beta_v\gamma_h}$$

(with $i_v^\ast=\frac{C_0\beta_h\beta_v-\gamma_h\gamma_v}{\beta_h(\beta_v+\gamma_v)}$ in Case I). The disease-free equilibrium is globally asymptotically stable for $\mathcal R_0\le1$ (exponentially for $\mathcal R_0<1$) and unstable for $\mathcal R_0>1$, in which case the endemic equilibrium is globally asymptotically stable from any initial condition with positive infection.

## Expansion

Global stability uses the Lyapunov-type monotonicity of this cooperative system. The endemic levels solve $\beta_hi_v(1-i_h)=\gamma_hi_h$ and $\beta_vi_h(C_0-i_v)=\gamma_vi_v$, and are positive iff $C_0\beta_h\beta_v>\gamma_h\gamma_v$, i.e. $\mathcal R_0>1$.

## Depends on

- [Next-generation basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Case I fluid limit of the host–vector SIS](case-i-fluid-limit-of-the-host-vector-sis.md)

## Proof depends on

None.

## Sources

- Xin Liu, Anuj Mubayi, Dominik Reinhold, Liu Zhu, "Approximation Methods for Analyzing Multiscale Stochastic Vector-borne Epidemic Models", arXiv:1806.03778: Theorem 3.2. <https://doi.org/10.48550/arXiv.1806.03778> Published version: Mathematical Biosciences 309 (2019) 42–65, <https://doi.org/10.1016/j.mbs.2019.01.003>.
