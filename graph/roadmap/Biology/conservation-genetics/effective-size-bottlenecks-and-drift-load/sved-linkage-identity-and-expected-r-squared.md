# Sved's linkage-identity theorem for the expected squared correlation between loci

In a finite population, the probability that two chromosome segments are identical by descent at two loci with recombination fraction $c$ is about $1/(1+4Nc)$, which approximates the expected squared linkage disequilibrium $r^2$.

Consider a diploid population of effective size $N$ and two loci with recombination fraction $c \in (0, \tfrac12]$. Let $Q$ be the equilibrium probability that two randomly chosen chromosome segments spanning both loci are identical by descent at both loci (linkage identity), relative to an ancestral population in which loci were unlinked in identity.

**Theorem (Sved, 1971).** For large $N$ and small $c$, the recursion $Q' = \Bigl(\tfrac{1}{2N} + \bigl(1-\tfrac{1}{2N}\bigr)Q\Bigr)\,(1-c)^2$ has equilibrium

$$
Q \approx \frac{1}{1 + 4Nc},
$$

and the expected squared correlation of allelic states at the two loci is approximated by $Q$, the heuristic relation $\mathbb E[r^2] \approx 1/(1 + 4Nc)$ that motivated linkage-disequilibrium estimators of effective size; this is an approximation and not an exact identity in standard two-locus models.

## Depends on

- [Consistency of the linkage-disequilibrium estimator of effective population size under a calibration hypothesis](../../population-genetics/effective-population-size/ld-based-effective-size-estimator-definition-and.md)
- [Ohta–Kimura standardized disequilibrium $\sigma_d^2$](../../coalescent-theory/two-locus-coalescent/sigma-dsq-eq.md)

## Proof depends on

- [Geometric decay of heterozygosity under Wright–Fisher drift](../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-locus identity by descent in a finite population with recombination.
2. Recursion for linkage identity and its approximate equilibrium $1/(1+4Nc)$.
3. Heuristic relation between linkage identity and $\mathbb E[r^2]$ and its use for effective-size estimation.

## Sources

- [Sved, *Linkage disequilibrium and homozygosity of chromosome segments in finite populations*, Theoretical Population Biology (1971)](https://doi.org/10.1016/0040-5809(71)90011-6)
