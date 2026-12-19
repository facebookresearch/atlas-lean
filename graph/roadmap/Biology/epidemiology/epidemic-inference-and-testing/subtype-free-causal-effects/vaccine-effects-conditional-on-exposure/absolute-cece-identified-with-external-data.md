# Absolute CECE identified with external data

In a vaccine trial where nobody measures exposure to the infectious agent, this page asks what outside information would pin down the vaccine's absolute effect on the outcome among the exposed. It also asks how that effect is then expressed through the trial's arms.

**Setting.** In a trial, $A \in \{0, 1\}$ is vaccine assignment, $E \in \{0, 1\}$ indicates exposure to the infectious agent (unmeasured), and $Y \ge 0$ is the outcome (for example symptomatic disease), with $Y = 0$ when the outcome does not occur and finite expectation. The counterfactuals under assignment $a$ are $E^{a}, Y^{a}$. $E(\cdot)$ and $E(\cdot \mid \cdot)$ denote expectation and conditional expectation, and $P$ denotes probability. The **causal effect conditional on exposure** (CECE) contrasts $E(Y^{a=1} \mid E = 1)$ with $E(Y^{a=0} \mid E = 1)$. The **absolute CECE** is the difference $E(Y^{a=0} \mid E = 1) - E(Y^{a=1} \mid E = 1)$. The **attack risk among exposed unvaccinated people** is $E(Y \mid E = 1, A = 0)$. The **exposure probability** is $P(E = 1 \mid A = 0)$.

**Assumptions.**

- No effect on exposure: $E^{a=1} = E^{a=0}$ (plausible in a blinded trial), so $E = E^{a}$ for both $a$.
- Treatment exchangeability $(Y^{a}, E^{a}) \perp A$, positivity $P(A = a) > 0$, and consistency ($A = a \Rightarrow E = E^{a}, Y = Y^{a}$); all hold by randomization.
- Exposure necessity: $E^{a} = 0 \Rightarrow Y^{a} = 0$ for both $a$.

**Proposition (point identification with external data).** Under these assumptions and $E(Y \mid A = 0) > 0$,

$$E(Y^{a=0} \mid E = 1) - E(Y^{a=1} \mid E = 1) = E(Y \mid E = 1, A = 0)\Bigl(1 - \frac{E(Y \mid A = 1)}{E(Y \mid A = 0)}\Bigr) = \frac{E(Y \mid A = 0) - E(Y \mid A = 1)}{P(E = 1 \mid A = 0)},$$

so external knowledge of the attack risk among exposed unvaccinated people, or of the exposure probability, identifies the absolute effect.

## Depends on

- [Finite-population average treatment effect](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/ate.md)

## Proof depends on

None.

## Expansion

Exposure necessity gives $E(Y \mid A = a) = P(E = 1 \mid A = a)\,E(Y \mid E = 1, A = a)$. So $E(Y \mid A = 0) > 0$ forces $P(E = 1 \mid A = 0) > 0$, and every quantity in the equalities is then well defined. No effect on exposure, together with randomization, makes $P(E = 1 \mid A = a) = P(E = 1)$ the same in both arms. The unknown exposure probability cancels in the ratio but not in the difference. That is why supplying either $E(Y \mid E = 1, A = 0)$ or $P(E = 1 \mid A = 0)$ from outside the trial fixes the absolute effect.

## Sources

- M. J. Stensrud, L. Smith, "Identification of vaccine effects when exposure status is unknown", Epidemiology 34 (2023), Proposition 3, equations (11)-(12), <https://doi.org/10.1097/ede.0000000000001573> (PMC9891279).
