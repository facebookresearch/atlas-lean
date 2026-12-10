# Disease elimination from the SEIR admissible set

This page concerns the SEIR epidemic model steered by social-distancing and quarantine inputs under a hospital-capacity cap on the infectious fraction. It asks whether, from a state from which the cap can be kept forever, some admissible input also makes the disease die out, and where the susceptible fraction then settles.

**Setting.** Population fractions $S, E, I, R$ follow the controlled SEIR model

$$\dot S = -\beta(t)SI, \qquad \dot E = \beta(t)SI - \eta E, \qquad \dot I = \eta E - \gamma(t)I, \qquad \dot R = \gamma(t)I,$$

with $S + E + I + R = 1$, incubation rate $\eta > 0$, and inputs $\beta(t) \in [\beta_{\min},\beta_{\mathrm{nom}}]$ (social distancing lowers the contact rate) and $\gamma(t) \in [\gamma_{\mathrm{nom}},\gamma_{\max}]$ (quarantine raises the removal rate), $0 < \beta_{\min} < \beta_{\mathrm{nom}}$, $0 < \gamma_{\mathrm{nom}} < \gamma_{\max}$. An admissible input is a measurable, locally essentially bounded function $t \mapsto (\beta(t),\gamma(t))$ with values in these intervals for all $t \ge 0$. The state $x = (S,E,I)$ starts at $x^0 = (S^0,E^0,I^0)$ and must satisfy the hospital-capacity constraint $I(t) \le I_{\max}$, defining the state set $\mathbb{X}$. Limits are taken as $t \to \infty$. Define the **admissible set** (viability kernel) $\mathcal{A} = \{x^0 \in \mathbb{X} : \exists$ admissible input with $x(t) \in \mathbb{X}$ for all $t \ge 0\}$.

**Lemma.** From every $x^0 \in \mathcal{A}$ some admissible input keeps the state in $\mathbb{X}$ forever with $\lim E = \lim I = 0$, and, when $E^0 + I^0 > 0$, with $\lim S \le \gamma_{\max}/\beta_{\min}$.

## Remarks

Esterhuizen et al. state the bound on $\lim S$ for every $x^0 \in \mathcal{A}$ (Lemma 1, item 1) and obtain it from the sign of the derivative of $E + I$, positive when $S > \gamma/\beta$: the terminal value of $S$ "has to satisfy" $\lim S \le \lim \gamma(t)/\beta(t) \le \gamma_{\max}/\beta_{\min}$ "in order for" $\lim E = \lim I = 0$ "to hold" (proof of Lemma 1). The bound fails at disease-free states; see the Expansion.

## Expansion

Derived here, not stated in the source: a disease-free state $(S^0, 0, 0)$ with $\gamma_{\max}/\beta_{\min} < S^0 \le 1$ lies in $\mathcal{A}$, and from it $E = I = 0$ for all time and $S \equiv S^0$, so $\lim S > \gamma_{\max}/\beta_{\min}$ under every input. When $E^0 + I^0 > 0$, $E + I \ge (E^0 + I^0)\,e^{-\gamma_{\max} t} > 0$ for all $t$, and the source's argument applies.

## Sources

- Willem Esterhuizen, Philipp Sauerteig, Stefan Streif and Karl Worthmann, "MPC without Terminal Ingredients Tailored to the SEIR Compartmental Epidemic Model", Systems & Control Letters 193 (2024) 105908, <https://doi.org/10.1016/j.sysconle.2024.105908>. Read in its arXiv version, arXiv:2403.09151v2 (10 June 2024), <https://arxiv.org/abs/2403.09151v2>, which states this result in Section 2.2, Lemma 1, assertion 1; <https://doi.org/10.48550/arXiv.2403.09151>. The published version did not open.
