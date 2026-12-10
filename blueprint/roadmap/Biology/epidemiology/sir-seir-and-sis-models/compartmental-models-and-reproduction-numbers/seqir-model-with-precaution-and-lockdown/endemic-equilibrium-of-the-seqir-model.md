# Endemic equilibrium of the SEQIR model

This page concerns the endemic equilibria of the SEQIR model of COVID-19 with precaution and lockdown. It asks when an equilibrium with the infection present exists, whether it is unique, and what its coordinates are, in terms of the basic reproduction number.

Consider the system

$$\begin{aligned}
S' &= A - kSE + b_1 Q - dS - pMS, \\
E' &= kSE - (b_2 + \alpha + \sigma + d)E, \\
Q' &= b_2 E - (b_1 + c + d)Q, \\
I' &= \alpha E + cQ - (\eta + d + \delta)I, \\
R' &= \eta I + \sigma E - dR + pMS,
\end{aligned}$$

with $k = \beta(1-\rho_1)(1-\rho_2)$, where $A > 0$ is recruitment, $\beta > 0$ the transmission rate, $\rho_1, \rho_2 \in (0,1)$ the precaution fractions of susceptibles and exposed, $b_2, \alpha, \sigma > 0$ the rates from $E$ to quarantine, to hospitalized infection and to recovery, $b_1, c > 0$ the rates from $Q$ back to $S$ and on to $I$, $\eta > 0$ recovery, $d > 0$ natural and $\delta \ge 0$ disease mortality, and $pM \ge 0$ the removal rate of susceptibles by the lockdown policy. Hospitalized individuals ($I$) are isolated and do not transmit.

Write $K = b_2 + \alpha + \sigma + d$, $m = b_1 + c + d$ and $D = b_2(c+d) + (\alpha + \sigma + d)\,m$. The basic reproduction number of the model, the spectral radius of its next-generation matrix with infected compartments $E, Q, I$, is $\mathcal R_0 = kA/\bigl((d + pM)K\bigr)$. An endemic equilibrium is an equilibrium $(S^*, E^*, Q^*, I^*, R^*)$ of the system, a point where all five right-hand sides vanish, with $E^* > 0$.

**Theorem.** An endemic equilibrium with $E^* > 0$ exists if and only if $\mathcal R_0 > 1$, and it is unique. Its coordinates are
$$S^* = \frac{K}{k}, \quad E^* = \frac{m\,\bigl(kA - (d+pM)K\bigr)}{k\,D}, \quad Q^* = \frac{b_2 E^*}{m}, \quad I^* = \frac{\alpha E^* + cQ^*}{\eta + d + \delta}, \quad R^* = \frac{\eta I^* + \sigma E^* + pMS^*}{d}.$$

## Depends on

- [Basic reproduction number of the SEQIR model](basic-reproduction-number-of-the-seqir-model.md)

## Proof depends on

- [Basic reproduction number of the SEQIR model](basic-reproduction-number-of-the-seqir-model.md)

## Expansion

At an endemic state $E' = 0$ with $E \ne 0$ forces $S^* = K/k$; $Q' = 0$ gives $Q^* = b_2E^*/m$; and substituting into $S' = 0$ gives $E^*(K - b_1b_2/m) = A - (d+pM)K/k$. Because $Km - b_1b_2 = D > 0$, $E^* > 0$ exactly when $kA > (d+pM)K$, i.e. $\mathcal R_0 > 1$.

## Sources

- M. Mandal, S. Jana, S. K. Nandi, A. Khatua, S. Adak, T. K. Kar, "A model based study on the dynamics of COVID-19: Prediction and control", *Chaos, Solitons & Fractals* 136 (2020) 109889, Section 3.3 (Equilibria) and the Note after it, <https://doi.org/10.1016/j.chaos.2020.109889> (PMC7218394).
