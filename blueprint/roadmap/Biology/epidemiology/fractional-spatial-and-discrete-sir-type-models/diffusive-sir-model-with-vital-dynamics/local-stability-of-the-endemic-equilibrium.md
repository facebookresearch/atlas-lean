# Local stability of the endemic equilibrium

This page concerns small perturbations of the steady state with persistent infection in a diffusive SIR model with recruitment and natural death on a bounded domain with no-flux boundary. It asks whether such perturbations die out.

**Model.** On a bounded domain $\Omega\subset\mathbb R^m$ with smooth boundary, let $S,I,R\ge 0$ be the local densities of susceptible, infected and removed individuals, with common diffusion (mobility) rate $\varepsilon>0$, recruitment $\Lambda>0$, transmission $\beta>0$, recovery $\gamma>0$, natural death $\mu>0$ and a constant intervention factor $\Theta\in(0,1]$:

$$\begin{aligned}
\partial_t S&=\varepsilon\Delta S+\Lambda-\beta\Theta SI-\mu S,\\
\partial_t I&=\varepsilon\Delta I+\beta\Theta SI-(\gamma+\mu)I,\\
\partial_t R&=\varepsilon\Delta R+\gamma I-\mu R,
\end{aligned}$$

with nonnegative, not identically zero initial data and homogeneous Neumann conditions $\partial_n S=\partial_n I=\partial_n R=0$ on $\partial\Omega$. Here $\Delta$ is the Laplacian in $x$ and $\partial_n$ is the outward normal derivative. Set

$$\mathcal R_0=\frac{\Lambda\beta\Theta}{\mu(\mu+\gamma)}.$$

For $\mathcal R_0>1$, the endemic equilibrium is $E_2=(S^*,I^*,R^*)$ with

$$S^*=\frac{\gamma+\mu}{\beta\Theta},\qquad I^*=\frac{\Lambda}{\gamma+\mu}-\frac{\mu}{\beta\Theta},\qquad R^*=\frac{\gamma}{\mu}I^*.$$

**Theorem.** If $\mathcal R_0>1$, $E_2$ is locally asymptotically stable.

## Depends on

- [Next-generation matrix basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Equilibria of the diffusive SIR model](equilibria-of-the-diffusive-sir-model.md)

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)

## Expansion

Expanding perturbations in the Neumann eigenfunctions of $-\Delta$ with eigenvalues $k^2\ge0$ gives, at $E_2$, a cubic whose Routh-Hurwitz coefficients are positive when $\mathcal R_0>1$, so all modes decay.

## Sources

- Li R, Song Y, Wang H, Jiang GP, Xiao M, "Reactive-diffusion epidemic model on human mobility networks: Analysis and applications to COVID-19 in China", Physica A 2022 Nov 21;609:128337, Theorem 3 (Section 3.2.1), <https://doi.org/10.1016/j.physa.2022.128337>, PMCID PMC9677564.
