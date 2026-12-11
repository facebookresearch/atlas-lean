# Instrument validity in the local average treatment effect model

Consider a [potential-outcomes model with binary instrument and treatment](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/potential-outcomes.md) on a probability space $(\Omega, \mathcal{F}, \Pr)$: an instrument $Z \in \{0, 1\}$ with $0 < \Pr(Z = 1) < 1$, potential treatments $D(z) \in \{0, 1\}$ and potential outcomes $Y(z, d)$ with values in a set $\mathcal{Y} \subseteq \mathbb{R}$, which this page assumes Borel so that the events below are measurable (the source writes only $\mathcal{Y} \subset \mathbb{R}$); the observed variables are $Z$, $D = D(Z)$ and $Y = Y(Z, D(Z))$. (The source writes $Y_{dz}$ for $Y(z, d)$ and $D_z$ for $D(z)$.) *IV validity* is the conjunction of:

1. (instrument exclusion) the [exclusion restriction](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/exclusion.md) holds with probability one: $Y(1, d) = Y(0, d)$ almost surely for $d = 0, 1$; write $Y_d$ for the common value;
2. (random assignment) the [independence assumption](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/independence.md) holds under $\Pr$: $Z$ is independent of $(D(0), D(1), Y(0, 0), Y(0, 1), Y(1, 0), Y(1, 1))$;
3. (instrument monotonicity, no defiers) the [monotonicity assumption](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/monotonicity.md) holds with probability one: $D(0) \le D(1)$ almost surely.

The linked exclusion and monotonicity pages state these restrictions for every unit; the source requires them only with probability one, and this page uses the source's form. The instrument relevance condition $\Pr(D = 1 \mid Z = 1) > \Pr(D = 1 \mid Z = 0)$ is not part of IV validity. The observable distributions are

$$
P(B, d) = \Pr(Y \in B, D = d \mid Z = 1), \qquad Q(B, d) = \Pr(Y \in B, D = d \mid Z = 0)
$$

for Borel sets $B \subseteq \mathcal{Y}$ and $d \in \{0, 1\}$. The [compliance types](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/compliance-type.md) of a unit are determined by $(D(0), D(1))$; under monotonicity there are almost surely no defiers, and the compliers are the units with $D(1) > D(0)$.

## Expansion

Statement prerequisites:

- [Potential-outcomes model with binary instrument and treatment](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/potential-outcomes.md)
- [Independence assumption for an instrument](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/independence.md)
- [Exclusion restriction for an instrument](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/exclusion.md)
- [Monotonicity assumption (no defiers)](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/monotonicity.md)
- [Compliance types of Angrist, Imbens and Rubin](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/compliance-type.md)

Proof prerequisites:

None: this page defines objects and states no result that needs a proof.

## Sources

- T. Kitagawa, "A test for instrument validity", *Econometrica* 83(5):2043–2063, 2015, <https://doi.org/10.3982/ECTA11974>: Section 1, the assumption "IV validity for binary $Z$", the definitions of $P$ and $Q$, and footnote 2.
