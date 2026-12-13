# Hadeler–Liberman fertility selection dynamics

This node covers single-locus diploid fertility selection and the dynamical examples of K. P. Hadeler and U. Liberman (1975). Under fertility selection a mating of a male of genotype $g_m$ with a female of genotype $g_f$ at one autosomal biallelic locus has fertility $f(g_m, g_f) \ge 0$, and the next zygote generation is the fertility-weighted mixture of Mendelian offspring laws, as on [Fertility selection at one autosomal locus](../../unequal-allele-frequencies-in-the-sexes-and-x-li/fertility-selection-model-and-mean-fitness-count.md). The dynamics act on genotype frequencies and need not reduce to allele frequencies.

1. (Multiplicative fertilities; Bodmer 1965) If $f(g_m, g_f) = u(g_m)\, v(g_f)$, the dynamics reduce exactly to sex-differential viability selection with male viabilities $u$ and female viabilities $v$, acting on the pair $(p_m, p_f)$ of allele frequencies in males and females after selection (item 1 of that page). The zygotes are in Hardy–Weinberg proportions only when $p_m = p_f$. When $u \propto v$ and the two sexes have the same genotype frequencies, as in a model without sexes, this holds in every generation, and the allele frequency follows ordinary diploid viability selection with viabilities $u$.
2. (General symmetric fertilities) In the model without sexes, with genotype frequencies $x$ on the simplex $\Delta^2$ and symmetric fertilities $f(g, g') = f(g', g) > 0$, the dynamics need not be governed by mean fertility $\bar f(x) = \sum_{g, g'} x_g x_{g'} f(g, g')$:
    - mean fertility can decrease from one generation to the next, starting from Hardy–Weinberg proportions (Pollak 1978);
    - there are symmetric fertilities with an attracting orbit of period two in the interior of $\Delta^2$, and symmetric fertilities with two distinct interior equilibria that are both locally asymptotically stable (Hadeler and Liberman 1975).

## Depends on

- [Fertility selection at one autosomal locus: multiplicative reduction and departure from Hardy–Weinberg proportions](../../unequal-allele-frequencies-in-the-sexes-and-x-li/fertility-selection-model-and-mean-fitness-count.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the discrete-time single-locus biallelic fertility-selection map on the genotype simplex $\Delta^2$ with a symmetric fertility matrix, and its two-sex form.
2. Explicit positive symmetric fertilities for which mean fertility decreases in one generation from Hardy–Weinberg proportions.
3. Explicit symmetric fertility matrices with an attracting interior orbit of period two, and with two simultaneously stable interior equilibria, with the eigenvalue computations that establish stability.

## Sources

- K. P. Hadeler and U. Liberman, "Selection models with fertility differences", *Journal of Mathematical Biology* 2 (1975), 19–32.
- W. F. Bodmer, "Differential fertility in population genetics models", *Genetics* 51 (1965), 411–424.
- E. Pollak, "With selection for fecundity the mean fitness does not necessarily increase", *Genetics* 90 (1978), 383–389.
