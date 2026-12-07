# Global stability of latent HIV model equilibria

This page concerns the long-time behaviour of a within-host HIV model with latently infected cells. It asks which equilibrium all solutions with positive initial data approach, depending on the reproduction number $R_L$.

**Model.** Let $T$ be uninfected CD4$^+$ T cells, $I$ productively infected cells, $L$ latently infected cells and $V$ free virus, all functions of time $t$ (a prime denotes $d/dt$):

$$
\begin{aligned}
T'&=\lambda-d_TT-kTV, & I'&=(1-p)kTV+\alpha L-d_II,\\
L'&=pkTV-\alpha L-d_LL, & V'&=Nd_II-d_VV,
\end{aligned}
$$

where $\lambda$ is the recruitment rate of uninfected T cells, $d_T$ their death rate, $k$ the rate of infection, $d_I$ the death rate of productively infected cells and $d_V$ the clearance rate of free virus. A fraction $p\in(0,1)$ of infections are latent, latent cells activate at rate $\alpha$ and are cleared at rate $d_L$, and each productively infected cell releases $N$ virions over its lifetime.

**Reproduction number and equilibria.**

$$
R_L=\frac{kN\lambda}{d_Td_V}\cdot\frac{(1-p)d_L+\alpha}{d_L+\alpha}.
$$

The non-infective equilibrium, written as $(T,I,L,V)$, is $E_{NI}=(\lambda/d_T,0,0,0)$. For $R_L>1$ the infective equilibrium is

$$
E_I=\Big(\frac{\lambda}{d_TR_L},\ \frac{d_Td_V}{kNd_I}(R_L-1),\ \frac{p\lambda}{R_L(d_L+\alpha)}(R_L-1),\ \frac{d_T}{k}(R_L-1)\Big).
$$

**Theorem.** If $R_L\le1$, $E_{NI}$ is globally asymptotically stable; if $R_L>1$, $E_I$ is globally asymptotically stable.

## Expansion

$R_L$ is the basic reproduction number of the standard target-cell model, $kN\lambda/(d_Td_V)$, multiplied by the probability that an infection eventually becomes productive. That happens immediately with probability $1-p$, or after latency with probability $p\,\alpha/(\alpha+d_L)$. Latency therefore lowers $R_L$ but cannot by itself eliminate infection once $R_L>1$; it does create a long-lived reservoir that persists under therapy. Global stability follows from Korobeinikov-type Lyapunov functions $\sum_ic_i(x_i-x_i^*\ln x_i)$, with weights chosen so that the latent and productive pathways combine, plus LaSalle's invariance principle.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Positive well-posedness of the latent HIV model](positive-well-posedness-of-the-latent-hiv-model.md)

## Sources

- Stephen Pankavich, "The Effects of Latent Infection on the Dynamics of HIV", arXiv:1312.3670: Theorem 3.3 (Section 3). <https://doi.org/10.48550/arXiv.1312.3670>
- Stephen Pankavich, "The Effects of Latent Infection on the Dynamics of HIV", Differential Equations and Dynamical Systems 24 (2016), 281–303 (published version). <https://doi.org/10.1007/s12591-014-0234-6>
