# Reproduction number and global stability of the CoVCom9 disease-free state

**Model.** The CoVCom9 model has nine compartments: susceptible $S$; exposed $E$ (asymptomatic, infectious with relative weight $\alpha_1$); symptomatic infectious $I$; quarantined suspects $Q$; test-positive $P$; hospitalized $H$; critical care $C$; self-isolated at home $F$ (confirmed-positive individuals on medication at home); and recovered $R$. Infection follows standard incidence,

$$f = \varphi\,\frac{\alpha_1E + I + \alpha_2Q + \alpha_3P + \beta_1H + \beta_2C + \beta_3F}{N}\,S,\qquad N = S+E+I+Q+P+H+C+F+R .$$

The infected subsystem, written with total exit rates $\pi_E = \epsilon_1+\epsilon_2+\mu+d_1$, $\pi_I = \gamma_1+\gamma_2+\mu+d_2$, $\pi_Q = \upsilon_1+\upsilon_2+\mu+d_3$, and similarly $\pi_P, \pi_H, \pi_C, \pi_F$, is

$$E' = f - \pi_E E,\quad I' = \epsilon_1E - \pi_I I,\quad Q' = \epsilon_2E - \pi_Q Q,\quad P' = \gamma_1I + \upsilon_1Q - \pi_P P,$$

$$H' = \rho_1P + \eta C + \delta_2F - \pi_H H,\quad C' = \rho_2P + \kappa_2H - \pi_C C,\quad F' = \rho_3P + \kappa_3H - \pi_F F .$$

The source's (2.3f) prints $\delta_2Q$ in the $H$ equation; $\delta_2F$ is the term its (2.3h), $V$ (3.11) and $J_V$ (3.14), from which $\mathcal R_0$ (3.15) is computed, use, so the page writes $\delta_2F$. Susceptibles are recruited at rate $\Lambda$ and also receive released quarantined individuals and recovered individuals who lose immunity.

**Reproduction number.** Let $\Theta = \frac{\epsilon_1\gamma_1}{\pi_E\pi_I} + \frac{\epsilon_2\upsilon_1}{\pi_E\pi_Q}$ and $\Delta = \pi_H\pi_C\pi_F - \delta_2\kappa_3\pi_C - \eta\kappa_2\pi_F$. Then

$$\mathcal{R}_0 = \varphi\Big\{\frac{\alpha_1}{\pi_E} + \frac{\epsilon_1}{\pi_E\pi_I} + \frac{\alpha_2\epsilon_2}{\pi_E\pi_Q} + \frac{\Theta}{\pi_P}\Big(\alpha_3 + \beta_1\frac{\rho_1\pi_C\pi_F + \delta_2\rho_3\pi_C + \eta\rho_2\pi_F}{\Delta} + \beta_2\frac{\rho_2\pi_H\pi_F + \kappa_2\rho_1\pi_F + \delta_2(\kappa_2\rho_3 - \kappa_3\rho_2)}{\Delta} + \beta_3\frac{\rho_3\pi_H\pi_C + \kappa_3\rho_1\pi_C + \eta(\kappa_3\rho_2 - \kappa_2\rho_3)}{\Delta}\Big)\Big\}.$$

**Theorem.** Assume $\Lambda > 0$, $\mu > 0$, $\varphi \ge 0$, $\alpha_1, \alpha_2, \alpha_3, \beta_1, \beta_2, \beta_3 \in [0, 1]$ and every other rate nonnegative, and take the full system to be the seven equations above together with $S' = \Lambda + \upsilon_2 Q + \tau R - f - \mu S$ and $R' = \gamma_2 I + \kappa_1 H + \delta_1 F - \tau R - \mu R$. Then $\mathcal{R}_0 = \rho(FV^{-1})$ equals the expression above. Every solution on $t \ge 0$ with nonnegative compartments and $N(0) > 0$ keeps nonnegative compartments and $N(t) > 0$ for all $t \ge 0$, and for every $\varepsilon > 0$ eventually $N(t) \le \Lambda/\mu + \varepsilon$. The set $\Omega^{+}$ of nonnegative states with $0 < N \le \Lambda/\mu$ is forward invariant. If $\mathcal{R}_0 < 1$, the disease-free equilibrium $(\Lambda/\mu, 0, \dots, 0)$ is stable for solutions starting in $\Omega^{+}$ (for every $\varepsilon > 0$ there is $\delta > 0$ such that a solution starting in $\Omega^{+}$ within $\delta$ of it stays within $\varepsilon$ for all $t \ge 0$), and every solution starting in $\Omega^{+}$ converges to it. If $\mathcal{R}_0 > 1$, there is $\varepsilon > 0$ such that for every $\delta > 0$ some state of $\Omega^{+}$ within $\delta$ of the equilibrium has a solution on some $[0, T]$ that stays in $\Omega^{+}$ and ends at distance at least $\varepsilon$ from it (maximum norm).

## Expansion

Statement prerequisites:

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

Proof prerequisites:

- [LaSalle's invariance principle](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lasalle-s-invariance-principle/lasalle-invariant.md)
- [Threshold theorem, instability half, spectral form](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/exists-re-pos-jacobian-of-one-lt-r0.md)
- [Lyapunov's indirect method, instability](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Remarks

The source's claims beyond the statement above.

- "For any given nonnegative initial conditions in Eq. (2.4), the CoVCom9 model (2.3) has a nonnegative solution $\{S(t),E(t),I(t),Q(t),P(t),H(t),C(t),F(t),R(t)\}$ of the system (2.3) for all time $t\geq 0$ whenever the parameters are non-negative. Moreover $\lim_{t\rightarrow\infty}\sup N(t)\leq\frac{\Lambda}{\mu}$." (Acheampong et al., Lemma 1, with the displayed inequality (3.1) set inline)
- "The region defined by the closed set, $\Omega$ in Eq. (2.5) is positively invariant for the model (2.3) with nonnegative initial conditions (2.4) whenever the parameters are nonnegative." (Lemma 2)
- "The disease-free equilibrium state, $E_{0}$ of the CoVCom9 model (2.3) is globally asymptotically stable in $\Omega$ if $\mathcal{R}_{0}<1$ and unstable if $\mathcal{R}_{0}>1$." (Theorem 1)

## Sources

- E. Acheampong, E. Okyere, S. Iddi, J. H. K. Bonney, J. A. D. Wattis and R. L. Gomes, "Modelling COVID-19 Transmission Dynamics in Ghana", arXiv:2102.02984 (2021), Section 2 (model), Lemmas 1–2, the $\mathcal{R}_0$ derivation in Section 3, and Theorem 1, <https://doi.org/10.48550/arXiv.2102.02984>.
- Published version: E. Acheampong, E. Okyere, S. Iddi, J. H. K. Bonney, J. K. K. Asamoah, J. A. D. Wattis and R. L. Gomes, "Mathematical modelling of earlier stages of COVID-19 transmission dynamics in Ghana", Results in Physics 34 (2022), 105193, <https://doi.org/10.1016/j.rinp.2022.105193>.
