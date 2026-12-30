# Equilibria of the diffusive SIR model

This page lists the spatially constant steady states of a diffusive SIR model with recruitment, natural death and a constant intervention factor. It answers which steady states exist and how they depend on the basic reproduction number.

**Model.** On a bounded domain $\Omega\subset\mathbb R^m$ with smooth boundary, let $S,I,R\ge 0$ be the local densities of susceptible, infected and removed individuals, with common diffusion (mobility) rate $\varepsilon>0$, recruitment $\Lambda>0$, transmission $\beta>0$, recovery $\gamma>0$, natural death $\mu>0$ and a constant intervention factor $\Theta\in(0,1]$:

$$\begin{aligned}
\partial_t S&=\varepsilon\Delta S+\Lambda-\beta\Theta SI-\mu S,\\
\partial_t I&=\varepsilon\Delta I+\beta\Theta SI-(\gamma+\mu)I,\\
\partial_t R&=\varepsilon\Delta R+\gamma I-\mu R,
\end{aligned}$$

with homogeneous Neumann conditions $\partial_n S=\partial_n I=\partial_n R=0$ on $\partial\Omega$. Here $\Delta$ is the Laplacian in $x$ and $\partial_n$ is the outward normal derivative. An equilibrium is a constant triple $(S,I,R)$ at which all three right-hand sides vanish. Set

$$\mathcal R_0=\frac{\Lambda\beta\Theta}{\mu(\mu+\gamma)}.$$

**Proposition.** The disease-free equilibrium is $E_1=(\Lambda/\mu,0,0)$. If $\mathcal R_0>1$ there is a unique endemic equilibrium $E_2=(S^*,I^*,R^*)$ with $S^*=\frac{\gamma+\mu}{\beta\Theta}$, $I^*=\frac{\Lambda}{\gamma+\mu}-\frac{\mu}{\beta\Theta}$ and $R^*=\frac{\gamma}{\mu}I^*$.

## Depends on

- [Next-generation matrix basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- Li R, Song Y, Wang H, Jiang GP, Xiao M, "Reactive-diffusion epidemic model on human mobility networks: Analysis and applications to COVID-19 in China", Physica A 2022 Nov 21;609:128337, Equations (4)–(6), Section 3.2, equilibrium points (i) and (ii), <https://doi.org/10.1016/j.physa.2022.128337>, PMCID PMC9677564.
