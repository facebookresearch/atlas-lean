# Wagner-Saltzman-West inert-gas retention theorem

For a lung of many compartments, steady retention of an infused inert gas with partition coefficient $\lambda$ is $\int\lambda/(\lambda+s)\,dq(s)$; this transform determines the distribution from all $\lambda$, but not from finitely many gases, and its inverse is discontinuous in total variation.

Let blood flow be distributed over ventilation-perfusion ratios $s\in[0,\infty)$ according to a probability measure $q$, each compartment perfectly equilibrated, and let an inert gas obeying Henry's law with partition coefficient $\lambda>0$ be infused into mixed venous blood with no inspired gas. Let $R(\lambda)$ be the ratio of arterial to mixed venous partial pressure at steady state.

**Theorem (Wagner, Saltzman and West, 1974).** Under the hypotheses above

$$
R(\lambda)=\int_{[0,\infty)}\frac{\lambda}{\lambda+s}\,dq(s).
$$

The map $q\mapsto R|_{(0,\infty)}$ is injective, but retentions at finitely many values $\lambda_1,\dots,\lambda_m$ do not determine $q$; and the inverse is not continuous from the sup norm on retention curves to the total-variation norm on measures, so recovering $q$ requires regularization.

## Depends on

None.

## Proof depends on

- [Ventilation–perfusion mass-balance equation](../../respiration/ventilation-perfusion-and-diffusing-capacity/ventilation-perfusion-ratio-mass-balance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Steady-state mass balance of an infused inert gas in a single compartment
2. Superposition over a blood-flow distribution of ventilation-perfusion ratios and the retention transform
3. Injectivity for a continuum of partition coefficients, non-identifiability from finitely many gases, and discontinuity of the inverse in total variation

## Sources

- [P. D. Wagner, H. A. Saltzman and J. B. West, *Measurement of continuous distributions of ventilation-perfusion ratios: theory*, J. Appl. Physiol. 36 (1974), 588-599](https://doi.org/10.1152/jappl.1974.36.5.588)
