# SAIR disease-free equilibrium unstable if R0 > 1

This page concerns the stability of the disease-free equilibrium of the delayed SAIR epidemic model on an uncorrelated network. It asks what happens to this equilibrium, for every latent delay, when the basic reproduction number of the model is larger than one.

**Model.** On an uncorrelated network with degree distribution $p(k)$ over degrees $k_1, \dots, k_n$, mean degree $\langle k\rangle = \sum_k k\,p(k)$ and second moment $\langle k^2\rangle = \sum_k k^2 p(k)$, let $S_k, A_k, I_k, R_k$ be the fractions of degree-$k$ nodes that are susceptible, asymptomatically infected, symptomatically infected and removed, and

$$\Theta_A = \frac{1}{\langle k \rangle}\sum_{k'} k' p(k') A_{k'}, \qquad \Theta_I = \frac{1}{\langle k \rangle}\sum_{k'} k' p(k') I_{k'} .$$

With transmission rates $\beta_1$ (asymptomatic) and $\beta_2$ (symptomatic), probability $\alpha \in [0,1]$ that a new infection is asymptomatic, progression rate $m$ from $A$ to $I$ after a latent delay $\tau \ge 0$, and removal rates $\gamma_1, \gamma_2 > 0$,

$$\begin{aligned}
\dot S_k &= -k S_k(\beta_1\Theta_A + \beta_2 \Theta_I), \\
\dot A_k &= \alpha\, k S_k(\beta_1\Theta_A + \beta_2 \Theta_I) - m A_k(t-\tau) - \gamma_1 A_k, \\
\dot I_k &= (1-\alpha)\, k S_k(\beta_1\Theta_A + \beta_2 \Theta_I) + m A_k(t-\tau) - \gamma_2 I_k, \\
\dot R_k &= \gamma_1 A_k + \gamma_2 I_k .
\end{aligned}$$

The disease-free equilibrium is $S_k \equiv 1$, $A_k = I_k = R_k = 0$. Its basic reproduction number is

$$R_0 = \left( \frac{\alpha\beta_1}{m + \gamma_1} + \frac{\alpha\, m\, \beta_2}{(m + \gamma_1)\gamma_2} + \frac{(1-\alpha)\beta_2}{\gamma_2} \right) \frac{\langle k^2 \rangle}{\langle k \rangle} .$$

**Theorem.** The disease-free equilibrium is unstable for every $\tau \ge 0$ when $R_0 > 1$.

## Depends on

- [Basic reproduction number of network SAIR model](basic-reproduction-number-of-network-sair-model.md)

## Proof depends on

None.

## Sources

- C. Liu, X. Wu, R. Niu, X. Wu, R. Fan, "A new SAIR model on complex networks for analysing the 2019 novel coronavirus (COVID-19)", Nonlinear Dynamics 101 (2020) 1777–1787, Theorem 1 (i) (from Propositions 1 and 2), <https://doi.org/10.1007/s11071-020-05704-5> (PMC7299147).
