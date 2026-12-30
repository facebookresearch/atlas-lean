# Pair coalescence and the limits of effective size

For a constant-size haploid Cannings population with $N\ge 2$, write $\nu_i$ for the offspring count of parent $i$ and $c_N$ for the probability that two distinct children share a parent. When $c_N>0$, use $1/c_N$ generations as the pair clock. The pair-coalescence probability is $c_N=\mathbb E[\nu_1(\nu_1-1)]/(N-1)$. If $c_N=0$, as when every parent has exactly one child, lineages never coalesce and neither the time unit nor the effective size below is defined. For $c_N>0$ the coalescent effective size is $N_e=1/c_N$ in haploid units, the size of the Wright–Fisher population with the same pair-coalescence probability. It is a scaling factor of the coalescent time, not a census size, and it need not equal the total population size. Under fast migration it is a function of the deme sizes and the migration rates; under strong but non-conservative migration a subdivided population behaves as an unstructured one with a lowered variance effective size. The scaling describes the genealogy only when the limit is Kingman's coalescent. Migration on the coalescent timescale gives a structured coalescent, which has no effective size, and with highly skewed offspring numbers the genealogy converges to a coalescent with multiple mergers, which has no effective population size in the usual sense. So the binary Kingman limit is not universal, and $1/c_N$ alone does not determine the genealogy.

## Depends on

- [Cannings model of a haploid population](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md)
- [Offspring numbers of a parent map](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/offspring.md)
- [Pair-coalescence probability of a Cannings model](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md)
- [A linear clock for coalescent effective size](linear-clock-criterion-for-coalescent-effective-size.md)
- [Equal pair clocks and different three-lineage laws in two Cannings models](equal-pair-clocks-and-different-three-lineage-laws.md)

## Proof depends on

- [The probability that two distinct children share a parent](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/expect-pair.md)
- [Every parent has the same offspring factorial moments](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/factorial-moment-eq.md)
- [Möhle–Sagitov conditions for a Kingman genealogy limit](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/mohle-sagitov.md)
- [Möhle–Sagitov: genealogies converge to Kingman's in finite dimensions](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/tendsto-chain-fdd.md)
- [Explicit skew-offspring models and their Λ-coalescent limits](../../../coalescent-theory/multiple-merger-coalescents/coalescent-limits-of-cannings-models/explicit-skew-offspring-models.md)
- [Fast migration gives Kingman's coalescent with an effective population size](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/separation-of-time-scales-fast-migration-gives-k.md)
- [Structured coalescent for n lineages with a general migration matrix](../../../coalescent-theory/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md)
- [Distribution of the pairwise coalescence time in the island model](../../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)

## Expansion

1. Start from the factorial-moment formula $c_N=\mathbb E[\nu_1(\nu_1-1)]/(N-1)$. Relate it to offspring variance using exchangeability and the fixed total. Treat $c_N=0$ separately, including the case of one child per parent, without taking a reciprocal. For $c_N>0$, compare the pair clock with a haploid Wright–Fisher population and distinguish this scale from census size.
2. Specify the hypotheses for a Kingman limit on that clock and the mode of convergence. Use the two equal-clock models to test whether pair waiting times determine the genealogy of a larger sample. Treat the limiting merger processes for highly skewed offspring separately.
3. For structured populations, distinguish fast migration from migration on the coalescence timescale. Determine when deme sizes and migration yield a constant rescaling and when the deme configuration must be retained. Separate variance effective size under nonconservative migration from the coalescent criterion. Compare the harmonic-mean and random-clock regimes for fluctuating population size.

## Related results

- [Effective population size and the variance in family size](../../effective-population-size/effective-size-and-variance-in-family-size.md): the diploid family-size convention.
- [Coalescent effective size under random population-size fluctuations](../../effective-population-size/coalescent-effective-size-under-random-population-size-fluctuations.md)

## Sources

- P. Sjödin, I. Kaj, S. Krone, M. Lascoux and M. Nordborg, [*On the Meaning and Existence of an Effective Population Size*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1449138/), Genetics 169(2) (2005), 1061–1070, “The coalescent” (the two paragraphs defining and interpreting averaging), “Structured populations” (the comparison of migration and coalescence timescales) and “Discussion”, first paragraph.
- J. Wakeley, L. King, B. S. Low and S. Ramachandran, Gene genealogies within a fixed pedigree, and the robustness of Kingman's coalescent, Genetics 190 (2012), 1433–1445, equation (1). <https://doi.org/10.1534/genetics.111.135574> (not read; unverified).
- M. Nordborg, Coalescent theory, in D. J. Balding, M. Bishop and C. Cannings (eds.), *Handbook of Statistical Genetics*, Wiley, Chichester, 2001, pp. 179–212 (general reference for effective population size) (not read; unverified).
- M. Nordborg, The coalescent with partial selfing and balancing selection: an application of structured coalescent processes, in *Statistics in Molecular Biology and Genetics*, IMS Lecture Notes–Monograph Series 33 (1999), 56–76, Section 5.1, pp. 74–75. Open access at Project Euclid. <https://doi.org/10.1214/lnms/1215455547> (not read; unverified).
- N. A. Rosenberg and M. Nordborg, Genealogical trees, coalescent theory and the analysis of genetic polymorphisms, Nat. Rev. Genet. 3 (2002), 380–390, p. 383. <https://doi.org/10.1038/nrg795> (not read; unverified).
- B. Eldon and J. Wakeley, Coalescent processes when the distribution of offspring number among individuals is highly skewed, Genetics 172 (2006), 2621–2633, Introduction and Discussion. <https://doi.org/10.1534/genetics.105.052175> (not read; unverified).
