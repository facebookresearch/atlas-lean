# Sharp bounds on the absolute CECE

In a vaccine trial where nobody measures exposure to the infectious agent, this page asks how far the observed arms constrain the vaccine's effect on the outcome among the exposed. It looks at that effect on the absolute (difference) scale, and at which values that effect can actually take.

**Setting.** In a trial, $A \in \{0, 1\}$ is vaccine assignment, $E \in \{0, 1\}$ indicates exposure to the infectious agent (unmeasured), and $Y$ is the outcome (for example symptomatic disease), with counterfactuals $E^{a}, Y^{a}$ under assignment $a$. $E(\cdot)$ and $E(\cdot \mid \cdot)$ denote expectation and conditional expectation, and $P$ denotes probability. The **causal effect conditional on exposure** (CECE) contrasts $E(Y^{a=1} \mid E = 1)$ with $E(Y^{a=0} \mid E = 1)$. The **absolute CECE** is the difference $E(Y^{a=0} \mid E = 1) - E(Y^{a=1} \mid E = 1)$. The **risk difference** is $E(Y \mid A = 0) - E(Y \mid A = 1)$. The **conventional vaccine efficacy** is $1 - E(Y \mid A = 1) / E(Y \mid A = 0)$.

**Assumptions.**

- No effect on exposure: $E^{a=1} = E^{a=0}$ (plausible in a blinded trial), so $E = E^{a}$ for both $a$.
- Treatment exchangeability $(Y^{a}, E^{a}) \perp A$, positivity $P(A = a) > 0$, and consistency ($A = a \Rightarrow E = E^{a}, Y = Y^{a}$); all hold by randomization.
- Exposure necessity: $E^{a} = 0 \Rightarrow Y^{a} = 0$ for both $a$.

**Proposition (sharp bounds on the absolute CECE).** Under these assumptions, for $Y \in [0, 1]$ and $E(Y \mid A = 0) \ge E(Y \mid A = 1)$,

$$E(Y \mid A = 0) - E(Y \mid A = 1) \le E(Y^{a=0} \mid E = 1) - E(Y^{a=1} \mid E = 1) \le 1 - \frac{E(Y \mid A = 1)}{E(Y \mid A = 0)},$$

and these bounds are sharp: the lower bound is the risk difference (attained when everyone is exposed) and the upper bound is the conventional vaccine efficacy (attained when unvaccinated individuals have the outcome exactly when exposed).

## Depends on

- [Finite-population average treatment effect](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/ate.md)

## Proof depends on

- [Absolute CECE identified with external data](absolute-cece-identified-with-external-data.md)

## Sources

- M. J. Stensrud, L. Smith, "Identification of vaccine effects when exposure status is unknown", Epidemiology 34 (2023), assumptions (5) and (7)-(10), Proposition 2 and the Remark on Proposition 2, <https://doi.org/10.1097/ede.0000000000001573> (PMC9891279).
