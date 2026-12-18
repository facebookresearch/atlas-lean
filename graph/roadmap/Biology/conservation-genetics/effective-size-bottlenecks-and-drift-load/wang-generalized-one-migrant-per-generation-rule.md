# Wang's generalization of the one-migrant-per-generation rule for conservation

To keep differentiation below a target in a subdivided population, the required number of census migrants per generation scales with $N/N_e$, generalising the one-migrant-per-generation rule.

Consider $n \ge 2$ subpopulations of census size $N$ and effective size $N_e$ exchanging migrants at rate $m$ in an island model. At equilibrium under low mutation, $F_{ST} = 1/\bigl(1 + 4N_em\,(n/(n-1))^2\bigr)$. Let $F^\ast \in (0,1)$ be a target upper bound for $F_{ST}$.

**Theorem (Wang, 2004).** The condition $F_{ST} \le F^\ast$ holds if and only if the number of census migrants per generation satisfies

$$
Nm \ge \frac{N}{4N_e}\Bigl(\frac{n-1}{n}\Bigr)^{2}\Bigl(\frac{1}{F^\ast} - 1\Bigr).
$$

With $F^\ast = 0.2$ and many subpopulations this reduces to $Nm \ge N/N_e$, so the classical rule of one migrant per generation holds only when $N_e = N$; the source extends the calculation to unequal sex ratios, variance in family size and non-random migration, and also to bounds on the loss of heterozygosity.

## Depends on

- [Wright's $F_{ST} = 1/(1 + 4Nm)$](../../population-genetics/wright-s-island-model/tendsto-island-equilibrium.md)
- [Inbreeding, variance and eigenvalue effective population sizes](../../population-genetics/effective-population-size/effective-population-size-definitions.md)

## Proof depends on

- [Equilibrium $F_{ST}$ of Wright's island model](../../population-genetics/wright-s-island-model/island-equilibrium.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Island-model equilibrium $F_{ST}$ with a finite number of subpopulations.
2. Conversion from effective to census numbers of migrants under non-ideal demography.
3. The generalised migrant-number rule and its special cases.

## Sources

- [Wang, *Application of the One‐Migrant‐per‐Generation Rule to Conservation and Management*, Conservation Biology (2004)](https://doi.org/10.1111/j.1523-1739.2004.00440.x)
- [Mills and Allendorf, *The One‐Migrant‐per‐Generation Rule in Conservation and Management*, Conservation Biology (1996)](https://doi.org/10.1046/j.1523-1739.1996.10061509.x)
