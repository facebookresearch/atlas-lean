# Global convergence of the SAIR model

This page is about the SAIR epidemic model without births or deaths. In this model, both asymptomatic and symptomatic infectious people transmit the disease. The question is what happens to the two infectious classes as time tends to infinity.

**SAIR model.** With population fractions $S, A, I, R$ (susceptible, asymptomatic infectious, symptomatic infectious, removed), transmission rates $\beta_A, \beta_I > 0$, recovery rates $\gamma_A, \gamma_I > 0$ and symptom-onset rate $\delta > 0$,

$$\dot S = -\beta_A A S - \beta_I I S, \qquad \dot A = \beta_A A S + \beta_I I S - (\gamma_A + \delta) A, \qquad \dot I = \delta A - \gamma_I I, \qquad \dot R = \gamma_A A + \gamma_I I .$$

The simplex $\{(S,A,I) \in \mathbb{R}^3_{\ge 0} : S + A + I \le 1\}$ is invariant and the equilibria are exactly $\{(S, 0, 0) : S \in [0,1]\}$.

**Theorem.** Every solution in the simplex converges to the disease-free set $\{A = I = 0\}$; that is, $A(t) \to 0$ and $I(t) \to 0$ as $t \to \infty$.

## Proof sketch

Since $L_V(c)$ is compact and forward invariant, so each trajectory starting in it has a nonempty compact invariant $\omega$-limit set. $V$ is non-increasing and bounded below on $L_V(c)$, so it tends to a constant and is constant on the $\omega$-limit set, which therefore lies in $M$ and, being invariant, in $\Omega$; definiteness of $V$ was never used. For SAIR take $V = S + A + I$: then $\dot V = -(\gamma_A A + \gamma_I I) \le 0$, vanishing exactly on $\{A = I = 0\}$, which consists of equilibria and is invariant. The epidemic always burns out, and the final susceptible fraction depends on initial conditions, which is why convergence is to a set of equilibria rather than to one point. Linearizing at $(S_0, 0, 0)$ gives the reproduction number $R_0 = S_0\big(\beta_A + \beta_I\,\delta/\gamma_I\big)/(\gamma_A + \delta)$: an asymptomatic case infects at rate $\beta_A S_0$ for mean time $1/(\gamma_A + \delta)$ and becomes symptomatic with probability $\delta/(\gamma_A + \delta)$, then infects at rate $\beta_I S_0$ for mean time $1/\gamma_I$.

## Depends on

None.

## Proof depends on

- [Semidefinite LaSalle invariance principle](semidefinite-lasalle-invariance-principle.md)

## Sources

- S. Ansumali, S. Kaushal, A. Kumar, M. K. Prakash and M. Vidyasagar, "Modelling a pandemic with asymptomatic patients, impact of lockdown and herd immunity, with applications to SARS-CoV-2", Annual Reviews in Control 50 (2020), 432–447, Section 3.2 (Eqs. (26), (28) and (29)), Theorem 6, <https://doi.org/10.1016/j.arcontrol.2020.10.003>, PMCID: PMC7546280.
- M. Robinson and N. I. Stilianakis, "A model for the emergence of drug resistance in the presence of asymptomatic infections", Mathematical Biosciences 243 (2013), 163–177.
