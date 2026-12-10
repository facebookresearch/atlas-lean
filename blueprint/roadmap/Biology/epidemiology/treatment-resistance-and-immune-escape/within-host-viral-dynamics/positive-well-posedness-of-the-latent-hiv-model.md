# Positive well-posedness of the latent HIV model

This page concerns the basic behaviour of solutions of a within-host HIV model with latently infected cells. It asks whether solutions that start from positive populations exist, are unique, stay bounded on finite time intervals and keep every population positive.

**Model.** Let $T$ be uninfected CD4$^+$ T cells, $I$ productively infected cells, $L$ latently infected cells and $V$ free virus, all functions of time $t$ (a prime denotes $d/dt$):

$$
\begin{aligned}
T'&=\lambda-d_TT-kTV, & I'&=(1-p)kTV+\alpha L-d_II,\\
L'&=pkTV-\alpha L-d_LL, & V'&=Nd_II-d_VV,
\end{aligned}
$$

where $\lambda$ is the recruitment rate of uninfected T cells, $d_T$ their death rate, $k$ the rate of infection, $d_I$ the death rate of productively infected cells and $d_V$ the clearance rate of free virus. A fraction $p\in(0,1)$ of infections are latent, latent cells activate at rate $\alpha$ and are cleared at rate $d_L$, and each productively infected cell releases $N$ virions over its lifetime. The initial data are $T(0)$, $I(0)$, $L(0)$ and $V(0)$.

**Theorem.** For nonnegative parameters and positive initial data, solutions exist, are unique, and are bounded on $[0,t^*]$ for every $t^*>0$; they remain positive for all $t\ge0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stephen Pankavich, "The Effects of Latent Infection on the Dynamics of HIV", arXiv:1312.3670: Theorem 3.1 (Section 3). <https://doi.org/10.48550/arXiv.1312.3670>
- Stephen Pankavich, "The Effects of Latent Infection on the Dynamics of HIV", Differential Equations and Dynamical Systems 24 (2016), 281–303 (published version). <https://doi.org/10.1007/s12591-014-0234-6>
