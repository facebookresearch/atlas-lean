# Pollak's theorem: mean fertility need not increase under fertility selection

This node covers E. Pollak's counterexample (1978) showing that single-locus diploid fertility selection need not increase mean fertility. Under fertility selection at one autosomal biallelic locus with genotypes $\mathcal G = \{AA, Aa, aa\}$, a mating of genotypes $g, g'$ has fertility $f(g, g') \ge 0$ and the next zygote generation is the fertility-weighted mixture of Mendelian offspring laws, as formulated on [Fertility selection at one autosomal locus](../../unequal-allele-frequencies-in-the-sexes-and-x-li/fertility-selection-model-and-mean-fitness-count.md) (whose item 1 gives the reduction of multiplicative fertilities to sex-differential viability selection).

In the model without sexes, with adult genotype distribution $x$ on the simplex $\Delta^2$ and positive symmetric fertilities $f(g, g') = f(g', g) > 0$, the dynamics need not maximize mean fertility $\bar f(x) = \sum_{g, g'} x_g x_{g'} f(g, g')$: there exist positive symmetric fertility matrices $f$ for which $\bar f$ decreases strictly from one generation to the next, even starting from Hardy–Weinberg proportions (Pollak 1978).

## Depends on

- [Fertility selection at one autosomal locus: multiplicative reduction and departure from Hardy–Weinberg proportions](../../unequal-allele-frequencies-in-the-sexes-and-x-li/fertility-selection-model-and-mean-fitness-count.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the discrete-time single-locus biallelic symmetric fertility-selection map on the genotype simplex $\Delta^2$ and its mean fertility functional $\bar f(x)$.
2. An explicit exact rational positive symmetric fertility matrix and Hardy–Weinberg initial state for which $\bar f(x') < \bar f(x)$ in one generation (Pollak 1978).

## Sources

- E. Pollak, "With selection for fecundity the mean fitness does not necessarily increase", *Genetics* 90 (1978), 383–389.
- W. F. Bodmer, "Differential fertility in population genetics models", *Genetics* 51 (1965), 411–424 (background on multiplicative fertilities).
- K. P. Hadeler and U. Liberman, "Selection models with fertility differences", *Journal of Mathematical Biology* 2 (1975), 19–32 (background on single-locus fertility-selection models).
