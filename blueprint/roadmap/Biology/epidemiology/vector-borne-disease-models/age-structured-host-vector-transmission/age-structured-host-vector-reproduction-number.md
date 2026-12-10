# Age-structured host–vector reproduction number

This page is about the basic reproduction number of a transmission model with three human age classes (juvenile, adult, senior) and one vector population. It asks how this number is built from age-specific counts of vector-to-human and human-to-vector infections.

Humans are split into age classes $i \in \{J, A, S\}$ (juvenile, adult, senior) with maturation $J \to A$ at rate $\alpha$ and $A \to S$ at rate $\xi$, and each class into susceptible $S_i$, exposed $E_i$, asymptomatic $I_{Ai}$, symptomatic $I_{Si}$ and recovered $R_i$. Juveniles are recruited at rate $\pi_J$, class $i$ dies at rate $\mu_i$, exposed humans of class $i$ become infectious at rate $\sigma_i$, splitting into asymptomatic and symptomatic fractions, and recover at rates $\gamma_{Ai}, \gamma_{Si}$. Vectors are susceptible $S_M$, exposed $E_M$ or infectious $I_M$, recruited at rate $\pi_M$, dying at rate $\mu_M$ and becoming infectious at rate $\sigma_M$. With biting rate $b_M$, per-bite transmission probabilities $\beta_i$ (vector to human of class $i$) and $\beta_M$ (human to vector), and total human population $N_H$, the forces of infection are

$$\lambda_i = \frac{\beta_i b_M I_M}{N_H}, \qquad \lambda_M = \frac{\beta_M b_M \sum_{j} (I_{Aj} + I_{Sj})}{N_H}.$$

Infection classes move with their hosts on maturation. With $\mu_H = \min\{\mu_J, \mu_A, \mu_S\}$, the smallest human death rate, the total human population satisfies $N_H' \le \pi_J - \mu_H N_H$, so the feasible region $\Omega$ (human total at most $\pi_J/\mu_H$, vector total at most $\pi_M/\mu_M$) is positively invariant, and there is a unique disease-free equilibrium $\mathcal E_0$ with susceptible levels $S_J^*, S_A^*, S_S^*, S_M^*$.

The infected compartments are $x = (E_J, I_{AJ}, I_{SJ}, E_A, I_{AA}, I_{SA}, E_S, I_{AS}, I_{SS}, E_M, I_M)$, humans first, then vectors. Their equations are written as $\dot x = \mathcal F(x) - \mathcal V(x)$, where $\mathcal F$ holds the rates at which new infections enter these compartments and $\mathcal V$ holds all other flows into and out of them. The new-infection matrix is $F = D\mathcal F(\mathcal E_0)$ and the transfer matrix is $V = D\mathcal V(\mathcal E_0)$, the Jacobians with respect to $x$ at $\mathcal E_0$. $\rho$ denotes the spectral radius.

**Theorem.** With $F$ and $V$ the new-infection and transfer matrices at $\mathcal E_0$, the reproduction number is $\mathcal R_0 = \rho(FV^{-1}) = \sqrt{\mathcal R_{JM}\mathcal R_{MJ} + \mathcal R_{AM}\mathcal R_{MA} + \mathcal R_{SM}\mathcal R_{MS}}$, where $\mathcal R_{iM}$ is the expected number of humans of age class $i$ infected by one infectious vector over its infectious life, and $\mathcal R_{Mi}$ is the expected number of vectors that are infected by one newly infected human of age class $i$ over its whole infection (counting its progression through later age classes) and survive their latent period to become infectious.

The source writes this sum in the factored form $(\mathcal R_{JM}+\mathcal R_{AM}+\mathcal R_{SM})\mathcal R_{MH}$ of its Eq. (18) by moving the product of all human stage rates into its $\mathcal R_{MH}$; its individual factors are therefore not the counts its text names.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

Infection never passes human-to-human or vector-to-vector, so with infected compartments ordered as humans then vectors the matrix $FV^{-1}$ has the bipartite block form $\begin{pmatrix} 0 & K_{HM} \\ K_{MH} & 0 \end{pmatrix}$. Its spectral radius is $\sqrt{\rho(K_{HM}K_{MH})}$, and because each generation of vector infections has a single type ($E_M \to I_M$), $K_{MH} K_{HM}$ restricted to the vector type is the scalar $\sum_i \mathcal R_{iM}\mathcal R_{Mi}$; the square root reflects that a full human-to-human cycle takes two generations.

## Sources

- F. B. Agusto, S. Easley, K. Freeman, M. Thomas, "Mathematical model of three age-structured transmission dynamics of chikungunya virus", Computational and Mathematical Methods in Medicine 2016 (2016) 4320514, Eq. (18), <https://doi.org/10.1155/2016/4320514>, PMCID PMC4835678.
