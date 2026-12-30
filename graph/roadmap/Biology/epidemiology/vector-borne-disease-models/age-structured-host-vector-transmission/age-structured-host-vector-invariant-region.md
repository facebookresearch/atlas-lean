# Age-structured host–vector invariant region

This page is about a transmission model with three human age classes (juvenile, adult, senior) and one vector population. It asks whether solutions that start with no susceptible class above its disease-free level keep this property for all later times.

Humans are split into age classes $i \in \{J, A, S\}$ (juvenile, adult, senior) with maturation $J \to A$ at rate $\alpha$ and $A \to S$ at rate $\xi$, and each class into susceptible $S_i$, exposed $E_i$, asymptomatic $I_{Ai}$, symptomatic $I_{Si}$ and recovered $R_i$. Juveniles are recruited at rate $\pi_J$, class $i$ dies at rate $\mu_i$, exposed humans of class $i$ become infectious at rate $\sigma_i$, splitting into asymptomatic and symptomatic fractions, and recover at rates $\gamma_{Ai}, \gamma_{Si}$. Vectors are susceptible $S_M$, exposed $E_M$ or infectious $I_M$, recruited at rate $\pi_M$, dying at rate $\mu_M$ and becoming infectious at rate $\sigma_M$. With biting rate $b_M$, per-bite transmission probabilities $\beta_i$ (vector to human of class $i$) and $\beta_M$ (human to vector), and total human population $N_H$, the forces of infection are

$$\lambda_i = \frac{\beta_i b_M I_M}{N_H}, \qquad \lambda_M = \frac{\beta_M b_M \sum_{j} (I_{Aj} + I_{Sj})}{N_H}.$$

Infection classes move with their hosts on maturation. With $\mu_H = \min\{\mu_J, \mu_A, \mu_S\}$, the smallest human death rate, the total human population satisfies $N_H' \le \pi_J - \mu_H N_H$, so the feasible region $\Omega$ (human total at most $\pi_J/\mu_H$, vector total at most $\pi_M/\mu_M$) is positively invariant, and there is a unique disease-free equilibrium $\mathcal E_0$ with susceptible levels $S_J^*, S_A^*, S_S^*, S_M^*$.

$X$ denotes the state of the model, the vector $(S_J, E_J, I_{AJ}, I_{SJ}, R_J, S_A, \dots, R_S, S_M, E_M, I_M)$ of all its 18 compartments. A region is positively invariant when every solution that starts in it stays in it for all $t > 0$.

**Lemma.** For the model, $\Omega_1 = \{X \in \Omega : S_J \le S_J^*, S_A \le S_A^*, S_S \le S_S^*, S_M \le S_M^*\}$ is a region which is positively invariant.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. B. Agusto, S. Easley, K. Freeman, M. Thomas, "Mathematical model of three age-structured transmission dynamics of chikungunya virus", Computational and Mathematical Methods in Medicine 2016 (2016) 4320514, Section 2 (system (10)), Section 3.1, Lemmas 1–2, Lemma 4, <https://doi.org/10.1155/2016/4320514>, PMCID PMC4835678.
