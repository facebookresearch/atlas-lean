# Spencer–Marks constructionist theorem on the build-up of multiallelic polymorphism

When new alleles with random viabilities enter one at a time and invade a resident polymorphism, viability selection can build stable polymorphisms with many more alleles than random fitness matrices suggest; Spencer and Marks studied this constructionist process numerically.

Let a diploid locus evolve under deterministic viability selection with symmetric positive fitness matrix, from a single allele; at each step a new allele, with fitnesses $w_{i,\mathrm{new}}$ drawn independently from a fixed continuous distribution, is introduced at low frequency near the current stable equilibrium $\hat p$, and the system is then iterated until it settles.

**Theorem (Spencer and Marks, 1988).** Under the hypotheses above, a new allele increases when rare at the resident stable equilibrium $\hat p$ (which has positive mean fitness) if its marginal fitness there exceeds the mean fitness and decreases if it is smaller:

$$
\sum_i w_{i,\mathrm{new}}\,\hat p_i > \hat p^{\mathsf T}W\hat p \implies \text{the new allele increases when rare},
$$

after which the system need not settle on a unique new equilibrium. In the authors' simulations the iterated process routinely reached stable polymorphisms with numbers of alleles that random fitness matrices of the same size support only with small probability; this is a numerical finding for the distributions studied.

## Depends on

- [A viability matrix negative definite on the simplex directions gives a unique, locally stable multiallelic polymorphism](../../selection-theorems-and-social-evolution/baum-eagon-inequality-for-diploid-selection/multiallelic-stable-polymorphism-criterion.md)

## Proof depends on

- [A viability matrix negative definite on the simplex directions gives a unique, locally stable multiallelic polymorphism](../../selection-theorems-and-social-evolution/baum-eagon-inequality-for-diploid-selection/multiallelic-stable-polymorphism-criterion.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Viability selection and the invasion criterion at a stable resident equilibrium.
2. Iterated introduction of new alleles with random viabilities.
3. Simulation results on the numbers of alleles maintained.

## Sources

- [H. G. Spencer and R. W. Marks, *The maintenance of single-locus polymorphism. I. Numerical studies of a viability selection model*, Genetics 120 (1988), 605–613](https://doi.org/10.1093/genetics/120.2.605)
