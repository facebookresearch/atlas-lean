# Age-structured host–vector backward bifurcation

This page is about a transmission model with three human age classes (juvenile, adult, senior) and one vector population, where infectious humans can die of the disease. It asks whether a stable endemic state can exist together with the stable disease-free state when the reproduction number is below one.

Humans are split into age classes $i \in \{J, A, S\}$ (juvenile, adult, senior) with maturation $J \to A$ at rate $\alpha$ and $A \to S$ at rate $\xi$, and each class into susceptible $S_i$, exposed $E_i$, asymptomatic $I_{Ai}$, symptomatic $I_{Si}$ and recovered $R_i$. Juveniles are recruited at rate $\pi_J$, class $i$ dies at rate $\mu_i$, exposed humans of class $i$ become infectious at rate $\sigma_i$, splitting into asymptomatic and symptomatic fractions, and recover at rates $\gamma_{Ai}, \gamma_{Si}$. Vectors are susceptible $S_M$, exposed $E_M$ or infectious $I_M$, recruited at rate $\pi_M$, dying at rate $\mu_M$ and becoming infectious at rate $\sigma_M$. With biting rate $b_M$, per-bite transmission probabilities $\beta_i$ (vector to human of class $i$) and $\beta_M$ (human to vector), and total human population $N_H$, the forces of infection are

$$\lambda_i = \frac{\beta_i b_M I_M}{N_H}, \qquad \lambda_M = \frac{\beta_M b_M \sum_{j} (I_{Aj} + I_{Sj})}{N_H}.$$

Infection classes move with their hosts on maturation. There is a unique disease-free equilibrium $\mathcal E_0$ with susceptible levels $S_J^*, S_A^*, S_S^*, S_M^*$.

$\delta_{Ai}$ and $\delta_{Si}$ are the disease-induced death rates of asymptomatic and symptomatic humans of age class $i$. The modified model is the model above, except that $I_{Ai}$ and $I_{Si}$ are also removed at the rates $\delta_{Ai}$ and $\delta_{Si}$. Its disease-free equilibrium is again $\mathcal E_0$, because no humans are infected there.

The infected compartments are $E_i, I_{Ai}, I_{Si}$ ($i = J, A, S$), $E_M$ and $I_M$. For the modified model, $\tilde F$ is the Jacobian at $\mathcal E_0$ of the rates of new infections into these compartments, and $\tilde V$ is the Jacobian at $\mathcal E_0$ of all other flows into and out of them, including the disease-induced deaths. $\rho$ denotes the spectral radius.

Definition of the symbol $\tilde{\mathcal R}_0$: it is the reproduction number of the modified model, given by the formula

$$\tilde{\mathcal R}_0 = \rho(\tilde F \tilde V^{-1}).$$

So $\tilde{\mathcal R}_0$ is the basic reproduction number $\mathcal R_0 = \rho(FV^{-1})$ of the model without disease-induced death, computed again with the death rates $\delta_{Ai}, \delta_{Si}$ not zero.

A backward bifurcation at $\tilde{\mathcal R}_0 = 1$ means that, for $\tilde{\mathcal R}_0$ slightly below one, a stable endemic equilibrium exists together with the stable disease-free equilibrium $\mathcal E_0$. The centre-manifold coefficient condition is the source's inequality (G.9). Take a transmission parameter $\phi$ as the bifurcation parameter, with critical value $\phi^*$ at which $\tilde{\mathcal R}_0 = 1$. Let $f$ be the vector field of the modified model, with state $x$. Let $w$ and $v$ be right and left eigenvectors for the zero eigenvalue of the Jacobian of $f$ at $(\mathcal E_0, \phi^*)$. The condition is that the bifurcation coefficient $a = \sum_{k,i,j} v_k w_i w_j \, \partial^2 f_k / \partial x_i \partial x_j \, (\mathcal E_0, \phi^*)$ is positive.

**Theorem.** Adding disease-induced death rates to the infectious human classes, the modified model can undergo a backward bifurcation at $\tilde{\mathcal R}_0 = 1$ (a stable endemic equilibrium coexisting with the stable disease-free equilibrium for $\tilde{\mathcal R}_0 < 1$) when the centre-manifold coefficient condition holds.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Expansion

Disease-induced death makes $N_H$ fall with prevalence, which raises the per-capita biting pressure $b_M I_M/N_H$ on the remaining susceptibles; this positive feedback is the source of the backward bifurcation.

## Sources

- F. B. Agusto, S. Easley, K. Freeman, M. Thomas, "Mathematical model of three age-structured transmission dynamics of chikungunya virus", Computational and Mathematical Methods in Medicine 2016 (2016) 4320514, Theorem 7, <https://doi.org/10.1155/2016/4320514>, PMCID PMC4835678.
