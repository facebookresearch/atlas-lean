# Relative CECE equals the trial risk ratio

In a vaccine trial where nobody measures exposure to the infectious agent, this page asks what the two observed arms reveal about the vaccine's effect on the outcome among the exposed. It looks at that effect on the relative (risk ratio) scale.

**Setting.** In a trial, $A \in \{0, 1\}$ is vaccine assignment, $E \in \{0, 1\}$ indicates exposure to the infectious agent (unmeasured), and $Y \ge 0$ is the outcome (for example symptomatic disease), with $Y = 0$ when the outcome does not occur. The counterfactuals under assignment $a$ are $E^{a}, Y^{a}$. $E(\cdot)$ and $E(\cdot \mid \cdot)$ denote expectation and conditional expectation, and $P$ denotes probability. The **causal effect conditional on exposure** (CECE) contrasts $E(Y^{a=1} \mid E = 1)$ with $E(Y^{a=0} \mid E = 1)$. The **relative CECE** is the ratio $E(Y^{a=1} \mid E = 1) / E(Y^{a=0} \mid E = 1)$. The **relative principal stratum effect** among those exposed under either assignment is $E(Y^{a=1} \mid E^{a=0} = E^{a=1} = 1) / E(Y^{a=0} \mid E^{a=0} = E^{a=1} = 1)$. The **trial risk ratio** is $E(Y \mid A = 1) / E(Y \mid A = 0)$.

**Assumptions.**

- No effect on exposure: $E^{a=1} = E^{a=0}$ (plausible in a blinded trial), so $E = E^{a}$ for both $a$.
- Treatment exchangeability $(Y^{a}, E^{a}) \perp A$, positivity $P(A = a) > 0$, and consistency ($A = a \Rightarrow E = E^{a}, Y = Y^{a}$); all hold by randomization.
- Exposure necessity: $E^{a} = 0 \Rightarrow Y^{a} = 0$ for both $a$.

**Proposition (relative CECE).** Under these assumptions and $E(Y \mid A = 0) > 0$,

$$\frac{E(Y^{a=1} \mid E = 1)}{E(Y^{a=0} \mid E = 1)} = \frac{E(Y \mid A = 1)}{E(Y \mid A = 0)}:$$

the usual trial risk ratio is the risk ratio among the exposed, and also the relative principal stratum effect among those exposed under either assignment.

## Depends on

- [Finite-population average treatment effect](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/ate.md)

## Proof depends on

None.

## Expansion

Exposure necessity gives $E(Y \mid A = a) = P(E = 1 \mid A = a)\,E(Y \mid E = 1, A = a)$. No effect on exposure, together with randomization, makes $P(E = 1 \mid A = a) = P(E = 1)$ the same in both arms. The unknown exposure probability therefore cancels in the ratio. This mirrors the classical fact that an outcome measured with perfect specificity still gives unbiased risk ratios.

## Sources

- M. J. Stensrud, L. Smith, "Identification of vaccine effects when exposure status is unknown", Epidemiology 34 (2023), Proposition 1 and the discussion after it, <https://doi.org/10.1097/ede.0000000000001573> (PMC9891279).
