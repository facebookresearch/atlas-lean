# Basic reproduction number of the SEQIR model

This page concerns the SEQIR model of COVID-19 with precaution and lockdown. It asks which state is free of disease, and what the basic reproduction number is when it is computed by the next-generation matrix method with the exposed, quarantined and hospitalized classes as the infected compartments.

Consider the system

$$\begin{aligned}
S' &= A - kSE + b_1 Q - dS - pMS, \\
E' &= kSE - (b_2 + \alpha + \sigma + d)E, \\
Q' &= b_2 E - (b_1 + c + d)Q, \\
I' &= \alpha E + cQ - (\eta + d + \delta)I, \\
R' &= \eta I + \sigma E - dR + pMS,
\end{aligned}$$

with $k = \beta(1-\rho_1)(1-\rho_2)$, where $A > 0$ is recruitment, $\beta > 0$ the transmission rate, $\rho_1, \rho_2 \in (0,1)$ the precaution fractions of susceptibles and exposed, $b_2, \alpha, \sigma > 0$ the rates from $E$ to quarantine, to hospitalized infection and to recovery, $b_1, c > 0$ the rates from $Q$ back to $S$ and on to $I$, $\eta > 0$ recovery, $d > 0$ natural and $\delta \ge 0$ disease mortality, and $pM \ge 0$ the removal rate of susceptibles by the lockdown policy. Hospitalized individuals ($I$) are isolated and do not transmit.

Write $K = b_2 + \alpha + \sigma + d$ and $m = b_1 + c + d$. With the infected compartments $y = (E, Q, I)$, write their equations as $y' = \Phi(y) - \Psi(y)$. Here $\Phi(y) = (kSE, 0, 0)$ collects the new infections, and $\Psi(y) = \bigl(KE,\ mQ - b_2E,\ (\eta+d+\delta)I - \alpha E - cQ\bigr)$ collects all other transfers. Let $F$ and $V$ be the Jacobian matrices of $\Phi$ and $\Psi$ with respect to $y$ at the disease-free equilibrium. The basic reproduction number $\mathcal R_0$ is the spectral radius $\rho(FV^{-1})$ of the next-generation matrix $FV^{-1}$.

**Theorem.** The disease-free equilibrium is $E_0 = \bigl(S_0, 0, 0, 0, pMA/(d(d+pM))\bigr)$ with $S_0 = A/(d + pM)$, and the basic reproduction number (spectral radius of the next-generation matrix with infected compartments $E, Q, I$) is
$$\mathcal R_0 \;=\; \frac{kA}{(d + pM)\,K} \;=\; \frac{\beta(1-\rho_1)(1-\rho_2)\,A}{(d + pM)(b_2 + \alpha + \sigma + d)} .$$

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Expansion

At the disease-free state $E = Q = I = 0$, so $S' = 0$ gives $S_0 = A/(d+pM)$. Only $E$ receives new infections, so $F$ has the single nonzero entry $kS_0$ in position $(E, E)$, and $V$ is lower triangular with diagonal $(K, m, \eta + d + \delta)$; hence $\rho(FV^{-1}) = kS_0/K$.

Since $\mathcal R_0$ is decreasing in $\rho_1$, $\rho_2$ and $pM$, precautions and lockdown lower the threshold directly; the critical policy intensity is $pM = kA/K - d$.

## Sources

- M. Mandal, S. Jana, S. K. Nandi, A. Khatua, S. Adak, T. K. Kar, "A model based study on the dynamics of COVID-19: Prediction and control", *Chaos, Solitons & Fractals* 136 (2020) 109889, Section 3.2, Equation (3), <https://doi.org/10.1016/j.chaos.2020.109889> (PMC7218394).
