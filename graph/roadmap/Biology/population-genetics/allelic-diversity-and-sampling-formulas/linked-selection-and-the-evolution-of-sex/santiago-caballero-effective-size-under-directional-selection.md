# Santiago–Caballero effective size of linked neutral loci under directional selection

Inherited variance in selective advantage lowers effective size, and under continued directional selection the effect accumulates over generations at linked loci; in a simplified version of Santiago and Caballero's model the accumulation factor is a geometric series in the per-generation retention of association.

Let a population of $N$ diploids undergo continued directional selection with $C^2 \ge 0$ the variance among families of relative selective advantage. Adopt Robertson's approximation, in which the effective size is $N_e \approx N/(1 + Q^2C^2)$ with $Q$ the factor by which a family's initial selective advantage is accumulated in the long-term contribution of a linked neutral gene. In the simplified model, drift between generations is neglected and that association is retained with the fixed fraction $\lambda = G(1-r) \in [0,1)$ per generation, where $G \in [0,1)$ is the fraction of selective variance transmitted and $r$ the recombination fraction to the selected genes.

**Theorem (Santiago and Caballero, 1998).** Under these assumptions the accumulation factor is the geometric sum

$$
Q = \sum_{j \ge 0}\lambda^j = \frac{1}{1 - G(1-r)}, \qquad\text{so}\qquad N_e \approx \frac{N}{1 + C^2/\big(1 - G(1-r)\big)^2},
$$

and $Q$, and the reduction of $N_e$, decrease as $r$ increases, the reduction being strongest at tight linkage. The effective-size formula is an approximation inherited from Robertson's treatment of the variance of family contributions, not an exact identity. Santiago and Caballero's general result has separate factors for recombination, drift and selection and applies under conditions on genome length; the displayed formula is the stated special case.

## Depends on

- [Inbreeding, variance and eigenvalue effective population sizes](../../effective-population-size/effective-population-size-definitions.md)

## Proof depends on

- [Inbreeding, variance and eigenvalue effective population sizes](../../effective-population-size/effective-population-size-definitions.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Robertson's approximation for the effect of inherited selective advantage on effective size.
2. Retention of the neutral–selective association with fraction $G(1-r)$ per generation.
3. Geometric summation and the resulting approximate effective size; relation to the general formula.

## Sources

- [E. Santiago and A. Caballero, *Effective size and polymorphism of linked neutral loci in populations under directional selection*, Genetics 149 (1998), 2105–2117](https://doi.org/10.1093/genetics/149.4.2105)
