# Local stability of the SIVS disease-free state

This page concerns the degree-based SIVS model with imperfect vaccination on an uncorrelated network. It asks when the disease-free equilibrium of this model is locally asymptotically stable, in terms of the basic reproduction number $R_0$.

**Model.** On an uncorrelated network with degree distribution $P(k)$, $k = 1, \dots, n$, and mean degree $\langle k\rangle$, let $S_k, I_k, V_k \ge 0$ with $S_k + I_k + V_k = 1$ be the susceptible, infected and vaccinated fractions of degree-$k$ nodes, and $\Theta = \langle k\rangle^{-1}\sum_k k P(k) I_k$. With degree-dependent transmission rates $0 < \beta_V(k) < \beta_S(k)$ for vaccinated and unvaccinated nodes, vaccination rates $\varphi_k \ge 0$, waning rate $\phi > 0$ and recovery rate $\gamma > 0$:

$$\begin{aligned}
S_k' &= \gamma I_k - \beta_S(k) S_k\Theta + \phi V_k - \varphi_k S_k, \\
I_k' &= \big[\beta_S(k) S_k + \beta_V(k) V_k\big]\Theta - \gamma I_k, \\
V_k' &= \varphi_k S_k - \beta_V(k) V_k\Theta - \phi V_k .
\end{aligned}$$

The disease-free equilibrium is $S_k^0 = \phi/(\varphi_k + \phi)$, $I_k^0 = 0$, $V_k^0 = \varphi_k/(\varphi_k + \phi)$.

**Basic reproduction number.** Define

$$R_0 = \frac{1}{\gamma\langle k\rangle}\sum_{k=1}^{n} \frac{k P(k)\big[\phi\beta_S(k) + \varphi_k \beta_V(k)\big]}{\varphi_k + \phi}.$$

**Theorem.** The disease-free equilibrium is locally asymptotically stable if $R_0 < 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [$R_0$ as a threshold for the linearized infected subsystem](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Proof depends on

None.

## Expansion

New infections at the disease-free state enter class $k$ at rate $[\beta_S(k) S_k^0 + \beta_V(k) V_k^0]\Theta$, a rank-one next-generation matrix, so $R_0$ is its trace.

## Sources

- W. Lv, Q. Ke, K. Li, "Dynamical analysis and control strategies of an SIVS epidemic model with imperfect vaccination on scale-free networks", *Nonlinear Dynamics* 99 (2020) 1507–1523, Theorem 2. <https://doi.org/10.1007/s11071-019-05371-1> (PMC7089206).
