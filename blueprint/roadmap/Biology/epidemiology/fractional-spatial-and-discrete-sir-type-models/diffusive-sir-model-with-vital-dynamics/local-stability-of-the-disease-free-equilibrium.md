# Local stability of the disease-free equilibrium

This page concerns small perturbations of the infection-free steady state of a diffusive SIR model with recruitment and natural death on a bounded domain with no-flux boundary. It asks when such perturbations die out and when they grow.

**Model.** On a bounded domain $\Omega\subset\mathbb R^m$ with smooth boundary, let $S,I,R\ge 0$ be the local densities of susceptible, infected and removed individuals, with common diffusion (mobility) rate $\varepsilon>0$, recruitment $\Lambda>0$, transmission $\beta>0$, recovery $\gamma>0$, natural death $\mu>0$ and a constant intervention factor $\Theta\in(0,1]$:

$$\begin{aligned}
\partial_t S&=\varepsilon\Delta S+\Lambda-\beta\Theta SI-\mu S,\\
\partial_t I&=\varepsilon\Delta I+\beta\Theta SI-(\gamma+\mu)I,\\
\partial_t R&=\varepsilon\Delta R+\gamma I-\mu R,
\end{aligned}$$

with nonnegative, not identically zero initial data and homogeneous Neumann conditions $\partial_n S=\partial_n I=\partial_n R=0$ on $\partial\Omega$. Here $\Delta$ is the Laplacian in $x$ and $\partial_n$ is the outward normal derivative. Set

$$\mathcal R_0=\frac{\Lambda\beta\Theta}{\mu(\mu+\gamma)}.$$

The disease-free equilibrium is $E_1=(\Lambda/\mu,0,0)$.

**Theorem.** If $\mathcal R_0<1$, $E_1$ is locally asymptotically stable (and it is unstable if $\mathcal R_0>1$).

## Depends on

- [Next-generation matrix basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Equilibria of the diffusive SIR model](equilibria-of-the-diffusive-sir-model.md)

## Proof depends on

None.

## Expansion

Expanding perturbations in the Neumann eigenfunctions of $-\Delta$ with eigenvalues $k^2\ge0$ gives, at $E_1$, the factors $\lambda+\varepsilon k^2+\mu$ (twice) and $\lambda+\varepsilon k^2+(\gamma+\mu)(1-\mathcal R_0)$, so all modes decay iff $\mathcal R_0<1$.

## Sources

- Li R, Song Y, Wang H, Jiang GP, Xiao M, "Reactive-diffusion epidemic model on human mobility networks: Analysis and applications to COVID-19 in China", Physica A 2022 Nov 21;609:128337, Theorem 2 (Section 3.2.1), <https://doi.org/10.1016/j.physa.2022.128337>, PMCID PMC9677564.
