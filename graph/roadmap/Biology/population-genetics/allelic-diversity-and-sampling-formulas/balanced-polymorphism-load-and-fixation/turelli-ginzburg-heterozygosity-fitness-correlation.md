# Turelli–Ginzburg increase of average fitness with heterozygosity at stable product equilibria

Turelli and Ginzburg showed that, at stable multilocus polymorphisms without linkage disequilibrium maintained by heterozygote advantage under additive or multiplicative fitness, the average fitness of genotypes strictly increases with the number of heterozygous loci they carry.

Let $L \ge 1$ diallelic loci in an infinite randomly mating population undergo viability selection in discrete generations, with genotype fitness either additive, $w = \sum_lw^{(l)}(g_l)$, or multiplicative, $w = \prod_lw^{(l)}(g_l)$, across loci, where $g_l$ is the genotype at locus $l$ and all $w^{(l)} > 0$. Assume strict heterozygote advantage at every locus, $w^{(l)}(A_la_l) > \max\{w^{(l)}(A_lA_l), w^{(l)}(a_la_l)\}$, and consider the product equilibrium, in linkage equilibrium, at which every locus is at its interior one-locus equilibrium; let $\bar W_k$ be the mean fitness of genotypes heterozygous at exactly $k$ loci.

**Theorem (Turelli and Ginzburg, 1983).** Under the hypotheses above,

$$
\bar W_0 < \bar W_1 < \cdots < \bar W_L,
$$

so average fitness always increases with heterozygosity at such equilibria. Strict heterozygote advantage is what makes each one-locus polymorphism stable and the ordering strict: with neutral loci (all genotypic fitnesses equal at a locus) every frequency is an equilibrium and the class means need not differ. For arbitrary fitness schemes, and at equilibria with linkage disequilibrium, the authors' simulations suggest that the increase holds generally, but this is not a theorem.

## Depends on

None.

## Proof depends on

- [Directional selection, overdominance and underdominance at one locus](../../selection-migration-and-transmission/one-locus-selection-dynamics/one-locus-viability-selection-regimes.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Additive and multiplicative multilocus viability models and stable product equilibria.
2. Heterozygote advantage at each locus in the marginal one-locus fitnesses.
3. Monotonicity of class-mean fitness in the number of heterozygous loci; simulations for general schemes.

## Sources

- [M. Turelli and L. R. Ginzburg, *Should individual fitness increase with heterozygosity?*, Genetics 104 (1983), 191–209](https://doi.org/10.1093/genetics/104.1.191)
