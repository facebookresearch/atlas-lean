# Latent HIV model: E_NI is a saddle when R_L > 1

This page concerns the linearized behaviour of a within-host HIV model with latently infected cells near its non-infective equilibrium. That is the state with no infected cells and no virus, and the page asks about it when the reproduction number $R_L$ exceeds one.

**Model.** Let $T$ be uninfected CD4$^+$ T cells, $I$ productively infected cells, $L$ latently infected cells and $V$ free virus, all functions of time $t$ (a prime denotes $d/dt$):

$$
\begin{aligned}
T'&=\lambda-d_TT-kTV, & I'&=(1-p)kTV+\alpha L-d_II,\\
L'&=pkTV-\alpha L-d_LL, & V'&=Nd_II-d_VV,
\end{aligned}
$$

where $\lambda$ is the recruitment rate of uninfected T cells, $d_T$ their death rate, $k$ the rate of infection, $d_I$ the death rate of productively infected cells and $d_V$ the clearance rate of free virus. A fraction $p\in(0,1)$ of infections are latent, latent cells activate at rate $\alpha$ and are cleared at rate $d_L$, and each productively infected cell releases $N$ virions over its lifetime.

**Reproduction number and equilibrium.**

$$
R_L=\frac{kN\lambda}{d_Td_V}\cdot\frac{(1-p)d_L+\alpha}{d_L+\alpha}.
$$

The non-infective equilibrium, written as $(T,I,L,V)$, is $E_{NI}=(\lambda/d_T,0,0,0)$.

**Theorem.** For the model above, if $R_L>1$, $E_{NI}$ is an unstable saddle.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- Stephen Pankavich, "The Effects of Latent Infection on the Dynamics of HIV", arXiv:1312.3670: Theorem 3.2 (Section 3). <https://doi.org/10.48550/arXiv.1312.3670>
- Stephen Pankavich, "The Effects of Latent Infection on the Dynamics of HIV", Differential Equations and Dynamical Systems 24 (2016), 281–303 (published version). <https://doi.org/10.1007/s12591-014-0234-6>
