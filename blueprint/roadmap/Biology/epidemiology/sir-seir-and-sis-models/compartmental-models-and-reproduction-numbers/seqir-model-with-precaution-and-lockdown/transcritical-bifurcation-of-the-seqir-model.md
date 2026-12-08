# Transcritical bifurcation of the SEQIR model

This page concerns the SEQIR model of COVID-19 with precaution and lockdown. It asks what happens to its disease-free and endemic equilibria when the basic reproduction number crosses the threshold value one.

Consider the system

$$\begin{aligned}
S' &= A - kSE + b_1 Q - dS - pMS, \\
E' &= kSE - (b_2 + \alpha + \sigma + d)E, \\
Q' &= b_2 E - (b_1 + c + d)Q, \\
I' &= \alpha E + cQ - (\eta + d + \delta)I, \\
R' &= \eta I + \sigma E - dR + pMS,
\end{aligned}$$

with $k = \beta(1-\rho_1)(1-\rho_2)$, where $A > 0$ is recruitment, $\beta > 0$ the transmission rate, $\rho_1, \rho_2 \in (0,1)$ the precaution fractions of susceptibles and exposed, $b_2, \alpha, \sigma > 0$ the rates from $E$ to quarantine, to hospitalized infection and to recovery, $b_1, c > 0$ the rates from $Q$ back to $S$ and on to $I$, $\eta > 0$ recovery, $d > 0$ natural and $\delta \ge 0$ disease mortality, and $pM \ge 0$ the removal rate of susceptibles by the lockdown policy. Hospitalized individuals ($I$) are isolated and do not transmit.

Write $K = b_2 + \alpha + \sigma + d$. The basic reproduction number of the model, the spectral radius of its next-generation matrix with infected compartments $E, Q, I$, is $\mathcal R_0 = kA/\bigl((d + pM)K\bigr)$. The two equilibria are the disease-free equilibrium $E_0 = \bigl(A/(d+pM), 0, 0, 0, pMA/(d(d+pM))\bigr)$ and the endemic equilibrium, the equilibrium $(S^*, E^*, Q^*, I^*, R^*)$ with $E^* > 0$.

**Theorem.** For the system above, at $\mathcal R_0 = 1$ the two equilibria exchange stability (transcritical bifurcation).

## Depends on

- [Basic reproduction number of the SEQIR model](basic-reproduction-number-of-the-seqir-model.md)
- [Endemic equilibrium of the SEQIR model](endemic-equilibrium-of-the-seqir-model.md)

## Proof depends on

- [Endemic equilibrium of the SEQIR model](endemic-equilibrium-of-the-seqir-model.md)
- [Stability of the disease-free SEQIR equilibrium](stability-of-the-disease-free-seqir-equilibrium.md)

## Sources

- M. Mandal, S. Jana, S. K. Nandi, A. Khatua, S. Adak, T. K. Kar, "A model based study on the dynamics of COVID-19: Prediction and control", *Chaos, Solitons & Fractals* 136 (2020) 109889, Section 3.4, Theorem 3.3, <https://doi.org/10.1016/j.chaos.2020.109889> (PMC7218394).
