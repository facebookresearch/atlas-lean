# Robust invariance of the safe box in SEIR

This page concerns the SEIR epidemic model steered by social-distancing and quarantine inputs under a hospital-capacity cap on the infectious fraction. It asks which simple box of initial states keeps the cap and sees the disease die out whatever admissible input is applied, and where the susceptible fraction then settles.

**Setting.** Population fractions $S, E, I, R$ follow the controlled SEIR model

$$\dot S = -\beta(t)SI, \qquad \dot E = \beta(t)SI - \eta E, \qquad \dot I = \eta E - \gamma(t)I, \qquad \dot R = \gamma(t)I,$$

with $S + E + I + R = 1$, incubation rate $\eta > 0$, and inputs $\beta(t) \in [\beta_{\min},\beta_{\mathrm{nom}}]$ (social distancing lowers the contact rate) and $\gamma(t) \in [\gamma_{\mathrm{nom}},\gamma_{\max}]$ (quarantine raises the removal rate), $0 < \beta_{\min} < \beta_{\mathrm{nom}}$, $0 < \gamma_{\mathrm{nom}} < \gamma_{\max}$. An admissible input is a measurable, locally essentially bounded function $t \mapsto (\beta(t),\gamma(t))$ with values in these intervals for all $t \ge 0$. The state $x = (S,E,I)$ starts at $x^0 = (S^0,E^0,I^0)$ and must satisfy the hospital-capacity constraint (the cap) $I(t) \le I_{\max}$, defining the state set $\mathbb{X}$. Limits are taken as $t \to \infty$. Define

- the **admissible set** (viability kernel) $\mathcal{A} = \{x^0 \in \mathbb{X} : \exists$ admissible input with $x(t) \in \mathbb{X}$ for all $t \ge 0\}$;
- the box $\mathbb{X}_{\mathrm{M}} = \{x \in \mathbb{X} : S \le \gamma_{\mathrm{nom}}/\beta_{\mathrm{nom}},\ E \le \gamma_{\mathrm{nom}}I_{\max}/\eta\}$.

Here $E$ and $I$ decay exponentially when there are constants $\Gamma > 0$ and $\kappa > 0$ with $\|(E(t),I(t))\| \le \Gamma e^{-\kappa t}\|(E^0,I^0)\|$ for all $t \ge 0$, where $\|\cdot\|$ is the Euclidean norm.

**Lemma.** The box $\mathbb{X}_{\mathrm{M}}$ is robustly invariant: for every admissible input the state stays in $\mathbb{X}_{\mathrm{M}} \subseteq \mathcal{A}$, the cap is never violated, $E$ and $I$ decay exponentially, and $\lim S \le \gamma_{\mathrm{nom}}/\beta_{\mathrm{nom}}$.

## Sources

- Willem Esterhuizen, Philipp Sauerteig, Stefan Streif and Karl Worthmann, "MPC without Terminal Ingredients Tailored to the SEIR Compartmental Epidemic Model", Systems & Control Letters 193 (2024) 105908, <https://doi.org/10.1016/j.sysconle.2024.105908>. Read in its arXiv version, arXiv:2403.09151v2 (10 June 2024), <https://arxiv.org/abs/2403.09151v2>, which states this result in Section 2.2 (the sets (3)–(5)), Lemma 1, assertion 2, and the remark after it; <https://doi.org/10.48550/arXiv.2403.09151>. The published version did not open.
