# Age-structured host–vector global stability

This page is about a transmission model with three human age classes (juvenile, adult, senior) and one vector population. It asks when the disease-free equilibrium attracts every solution that starts in a region where no susceptible class is above its disease-free level.

Humans are split into age classes $i \in \{J, A, S\}$ (juvenile, adult, senior) with maturation $J \to A$ at rate $\alpha$ and $A \to S$ at rate $\xi$, and each class into susceptible $S_i$, exposed $E_i$, asymptomatic $I_{Ai}$, symptomatic $I_{Si}$ and recovered $R_i$. Juveniles are recruited at rate $\pi_J$, class $i$ dies at rate $\mu_i$, exposed humans of class $i$ become infectious at rate $\sigma_i$, splitting into asymptomatic and symptomatic fractions, and recover at rates $\gamma_{Ai}, \gamma_{Si}$. Vectors are susceptible $S_M$, exposed $E_M$ or infectious $I_M$, recruited at rate $\pi_M$, dying at rate $\mu_M$ and becoming infectious at rate $\sigma_M$. With biting rate $b_M$, per-bite transmission probabilities $\beta_i$ (vector to human of class $i$) and $\beta_M$ (human to vector), and total human population $N_H$, the forces of infection are

$$\lambda_i = \frac{\beta_i b_M I_M}{N_H}, \qquad \lambda_M = \frac{\beta_M b_M \sum_{j} (I_{Aj} + I_{Sj})}{N_H}.$$

Infection classes move with their hosts on maturation. With $\mu_H = \min\{\mu_J, \mu_A, \mu_S\}$, the smallest human death rate, the total human population satisfies $N_H' \le \pi_J - \mu_H N_H$, so the feasible region $\Omega$ (human total at most $\pi_J/\mu_H$, vector total at most $\pi_M/\mu_M$) is positively invariant, and there is a unique disease-free equilibrium $\mathcal E_0$ with susceptible levels $S_J^*, S_A^*, S_S^*, S_M^*$.

$X$ denotes the state of the model, the vector of all its 18 compartments. $\Omega_1 = \{X \in \Omega : S_J \le S_J^*, S_A \le S_A^*, S_S \le S_S^*, S_M \le S_M^*\}$ is the region of states with no susceptible class above its disease-free level. It is positively invariant by [Age-structured host–vector invariant region](age-structured-host-vector-invariant-region.md). $\mathcal R_0 = \rho(FV^{-1})$ is the basic reproduction number of the model. Here $F$ and $V$ are the new-infection and transfer matrices of the infected compartments $E_i, I_{Ai}, I_{Si}, E_M, I_M$ at $\mathcal E_0$, and $\rho$ is the spectral radius.

**Theorem.** On $\Omega_1$, $\mathcal E_0$ is globally asymptotically stable whenever $\mathcal R_0 \le 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Age-structured host–vector reproduction number](age-structured-host-vector-reproduction-number.md)
- [Age-structured host–vector invariant region](age-structured-host-vector-invariant-region.md)

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

On $\Omega_1$ the force of infection is bounded by its value at the disease-free susceptible levels, so the infected subsystem is dominated by the linear system $\dot x \le (F - V)x$, whose solutions decay when $\rho(FV^{-1}) \le 1$; the comparison argument plus LaSalle's invariance principle give global stability.

## Sources

- F. B. Agusto, S. Easley, K. Freeman, M. Thomas, "Mathematical model of three age-structured transmission dynamics of chikungunya virus", Computational and Mathematical Methods in Medicine 2016 (2016) 4320514, Theorem 5, <https://doi.org/10.1155/2016/4320514>, PMCID PMC4835678.
