# Ancestral frequency spectrum conditional on the number of origins

Take a sample of $n\ge 2$ chromosomes at fixation of a recurrent-mutation sweep. Partition it by mutational origin of the beneficial allele according to the Ewens law with parameter $\Theta_b=2N_eu_b>0$, where $N_e$ is the haploid effective population size and $u_b$ is the per-generation mutation probability from the ancestral to the beneficial allele. Condition this partition to have $k$ blocks, where $2\le k\le n$. At the neutral site, assume no recombination with the selected site during the selective phase and consider only polymorphisms that arose before that phase.

Use the neutral-equilibrium spectrum as input: the number $J$ of origin haplotypes carrying the derived state of an ancestral polymorphism has probability $1/(jH_{k-1})$ at each integer $1\le j\le k-1$, where the derived state is the state created by mutation and $H_{k-1}=\sum_{i=1}^{k-1}1/i$. Given $k$, this law does not depend on the descendant partition. Given $J=j$ and the partition, the carrier blocks are a uniformly random $j$-element subset. An origin haplotype is the neutral genetic background inherited from the corresponding origin of the beneficial allele; different origins need not have distinct neutral sequences.

Write $c(m,h)$ for the number of permutations of $m\ge 0$ labels with exactly $h$ cycles, for integer $h$, and take it to be zero outside $0\le h\le m$. For each integer $1\le\ell\le n-1$, the probability $P_{n,k}(\ell)$ that exactly $\ell$ sampled chromosomes carry the derived state is

$$
P_{n,k}(\ell)=\frac{\binom{n}{\ell}}{H_{k-1}c(n,k)}\sum_{j=1}^{k-1}\frac{c(\ell,j)c(n-\ell,k-j)}{j\binom{k}{j}}.
$$

## Depends on

- [Selective-phase lineage events in a recurrent-mutation sweep](recurrent-mutation-sweep-coalescent.md)
- [Ewens sampling formula](../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)
- [Beta-binomial estimation of the beneficial mutation supply from soft sweeps](../../genealogy-based-inference-of-selection/soft-sweeps-from-recurrent-mutation/beta-binomial-estimation-of-the-beneficial-mutation-supply.md)

## Proof depends on

- [Sample carrier count for a fixed number of sweep origins](soft-sweep-carrier-count.md)

## Sources

- P. S. Pennings and J. Hermisson, “Soft Sweeps III: The Signature of Positive Selection from Recurrent Mutation,” PLoS Genetics 2 (2006), e186, doi:10.1371/journal.pgen.0020186, Analytical Derivations, Frequency distribution of ancestral variation, Equations (12), (14), and (16), p. 2010.
