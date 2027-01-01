# Age-structured host–vector local stability

This page is about a transmission model with three human age classes (juvenile, adult, senior) and one vector population. It asks how the basic reproduction number decides the local stability of the disease-free equilibrium.

Humans are split into age classes $i \in \{J, A, S\}$ (juvenile, adult, senior) with maturation $J \to A$ at rate $\alpha$ and $A \to S$ at rate $\xi$, and each class into susceptible $S_i$, exposed $E_i$, asymptomatic $I_{Ai}$, symptomatic $I_{Si}$ and recovered $R_i$. Juveniles are recruited at rate $\pi_J$, class $i$ dies at rate $\mu_i$, exposed humans of class $i$ become infectious at rate $\sigma_i$, splitting into asymptomatic and symptomatic fractions, and recover at rates $\gamma_{Ai}, \gamma_{Si}$. Vectors are susceptible $S_M$, exposed $E_M$ or infectious $I_M$, recruited at rate $\pi_M$, dying at rate $\mu_M$ and becoming infectious at rate $\sigma_M$. With biting rate $b_M$, per-bite transmission probabilities $\beta_i$ (vector to human of class $i$) and $\beta_M$ (human to vector), and total human population $N_H$, the forces of infection are

$$\lambda_i = \frac{\beta_i b_M I_M}{N_H}, \qquad \lambda_M = \frac{\beta_M b_M \sum_{j} (I_{Aj} + I_{Sj})}{N_H}.$$

Infection classes move with their hosts on maturation. With $\mu_H = \min\{\mu_J, \mu_A, \mu_S\}$, the smallest human death rate, the total human population satisfies $N_H' \le \pi_J - \mu_H N_H$, so the feasible region $\Omega$ (human total at most $\pi_J/\mu_H$, vector total at most $\pi_M/\mu_M$) is positively invariant, and there is a unique disease-free equilibrium $\mathcal E_0$ with susceptible levels $S_J^*, S_A^*, S_S^*, S_M^*$.

$\mathcal R_0 = \rho(FV^{-1})$ is the basic reproduction number of the model. Here $F$ and $V$ are the new-infection and transfer matrices at $\mathcal E_0$ of the infected compartments $E_i, I_{Ai}, I_{Si}$ ($i = J, A, S$), $E_M$ and $I_M$: $F$ is the Jacobian of the rates at which new infections enter these compartments, and $V$ is the Jacobian of all other flows into and out of them. $\rho$ denotes the spectral radius.

**Lemma.** $\mathcal E_0$ is locally asymptotically stable if $\mathcal R_0 < 1$ and unstable if $\mathcal R_0 > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Age-structured host–vector reproduction number](age-structured-host-vector-reproduction-number.md)

## Proof depends on

None.

## Sources

- F. B. Agusto, S. Easley, K. Freeman, M. Thomas, "Mathematical model of three age-structured transmission dynamics of chikungunya virus", Computational and Mathematical Methods in Medicine 2016 (2016) 4320514, Section 2 (system (10)), Section 3.1, Lemmas 1–2, Lemma 3, <https://doi.org/10.1155/2016/4320514>, PMCID PMC4835678.
