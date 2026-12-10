# Basic reproduction number of network SAIR model

This page concerns the SAIR epidemic model, with asymptomatic and symptomatic infection, on an uncorrelated network with a given degree distribution. It asks for the basic reproduction number of the model at its disease-free equilibrium, in terms of the model's rates and the moments of the degree distribution.

**Model.** On an uncorrelated network with degree distribution $p(k)$ over degrees $k_1, \dots, k_n$, mean degree $\langle k\rangle = \sum_k k\,p(k)$ and second moment $\langle k^2\rangle = \sum_k k^2 p(k)$, let $S_k, A_k, I_k, R_k$ be the fractions of degree-$k$ nodes that are susceptible, asymptomatically infected, symptomatically infected and removed, and

$$\Theta_A = \frac{1}{\langle k \rangle}\sum_{k'} k' p(k') A_{k'}, \qquad \Theta_I = \frac{1}{\langle k \rangle}\sum_{k'} k' p(k') I_{k'} .$$

With transmission rates $\beta_1$ (asymptomatic) and $\beta_2$ (symptomatic), probability $\alpha \in [0,1]$ that a new infection is asymptomatic, progression rate $m$ from $A$ to $I$ after a latent delay $\tau \ge 0$, and removal rates $\gamma_1, \gamma_2 > 0$,

$$\begin{aligned}
\dot S_k &= -k S_k(\beta_1\Theta_A + \beta_2 \Theta_I), \\
\dot A_k &= \alpha\, k S_k(\beta_1\Theta_A + \beta_2 \Theta_I) - m A_k(t-\tau) - \gamma_1 A_k, \\
\dot I_k &= (1-\alpha)\, k S_k(\beta_1\Theta_A + \beta_2 \Theta_I) + m A_k(t-\tau) - \gamma_2 I_k, \\
\dot R_k &= \gamma_1 A_k + \gamma_2 I_k .
\end{aligned}$$

The disease-free equilibrium is $S_k \equiv 1$, $A_k = I_k = R_k = 0$. Let $P$ be the $n \times n$ matrix $P_{ij} = k_i k_j p(k_j)/\langle k\rangle$ and $I_n$ the $n \times n$ identity matrix. Ordering infected compartments as $(A_k)_k, (I_k)_k$, the new-infection and transition matrices at the disease-free equilibrium are

$$F = \begin{pmatrix} \alpha\beta_1 P & \alpha\beta_2 P \\ (1-\alpha)\beta_1 P & (1-\alpha)\beta_2 P \end{pmatrix}, \qquad V = \begin{pmatrix} (m+\gamma_1) I_n & 0 \\ -m I_n & \gamma_2 I_n \end{pmatrix}$$

(the delay does not affect the next-generation matrix). The basic reproduction number is $R_0 = \rho(FV^{-1})$, the spectral radius of the next-generation matrix $FV^{-1}$.

**Proposition.** The basic reproduction number at the disease-free equilibrium $S_k \equiv 1$ is

$$R_0 = \left( \frac{\alpha\beta_1}{m + \gamma_1} + \frac{\alpha\, m\, \beta_2}{(m + \gamma_1)\gamma_2} + \frac{(1-\alpha)\beta_2}{\gamma_2} \right) \frac{\langle k^2 \rangle}{\langle k \rangle} .$$

The three terms are the expected transmissions per contact-weighted infection from the asymptomatic stage, from asymptomatic individuals who later become symptomatic, and from directly symptomatic infections.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

The matrix $P$ has rank one and unique non-zero eigenvalue $\operatorname{tr}P = \langle k^2\rangle/\langle k \rangle$. Then $FV^{-1} = \big(\begin{smallmatrix}\alpha\\1-\alpha\end{smallmatrix}\big)\big(c_A,\ \beta_2/\gamma_2\big) \otimes P$ with $c_A = \beta_1/(m+\gamma_1) + m\beta_2/((m+\gamma_1)\gamma_2)$; both Kronecker factors have rank one, so $\rho(FV^{-1})$ is the product of their traces, $\big(\alpha c_A + (1-\alpha)\beta_2/\gamma_2\big)\langle k^2\rangle/\langle k\rangle$. Interventions act on the bracket (reducing $\beta_1, \beta_2$, raising $\gamma_2$ by isolation) or on the network factor (reducing contacts of high-degree nodes).

## Sources

- C. Liu, X. Wu, R. Niu, X. Wu, R. Fan, "A new SAIR model on complex networks for analysing the 2019 novel coronavirus (COVID-19)", Nonlinear Dynamics 101 (2020) 1777–1787, Section 2 (Model and analysis), Eq. (2), <https://doi.org/10.1007/s11071-020-05704-5> (PMC7299147).
