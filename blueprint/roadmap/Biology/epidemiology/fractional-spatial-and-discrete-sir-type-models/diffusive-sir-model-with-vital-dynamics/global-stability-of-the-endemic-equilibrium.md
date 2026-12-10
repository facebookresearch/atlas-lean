# Global stability of the endemic equilibrium

This page concerns the long-time behaviour of positive solutions of a diffusive SIR model with recruitment and natural death on a bounded domain with no-flux boundary. It asks when every such solution approaches the steady state with persistent infection.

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

**Theorem.** If $\mathcal R_0>1$, $E_2$ is globally asymptotically stable among positive solutions.

## Depends on

- [Next-generation matrix basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Equilibria of the diffusive SIR model](equilibria-of-the-diffusive-sir-model.md)

## Proof depends on

None.

## Informally uses

- [Forward invariance of compact sublevel sets and LaSalle's principle for differential equations](../../../../Analysis/ordinary-differential-equations/forward-invariance-of-compact-sublevel-sets-and-lasalle-s-principle.md)

## Expansion

Global stability uses the Volterra-type Lyapunov functional

$$L_2=\int_\Omega\Big(S-S^*-S^*\ln\tfrac{S}{S^*}+I-I^*-I^*\ln\tfrac{I}{I^*}\Big)\,dx.$$

The reaction terms give the familiar nonpositive ODE derivative, and by the divergence theorem with Neumann conditions each diffusion term contributes $-\varepsilon c\int_\Omega\|\nabla u\|^2/u^2\,dx\le0$, so diffusion cannot destabilize the equilibrium; LaSalle's invariance principle concludes.

## Sources

- Li R, Song Y, Wang H, Jiang GP, Xiao M, "Reactive-diffusion epidemic model on human mobility networks: Analysis and applications to COVID-19 in China", Physica A 2022 Nov 21;609:128337, Theorem 5 (Section 3.2.2), <https://doi.org/10.1016/j.physa.2022.128337>, PMCID PMC9677564.
