# Pairwise ancestral process of an autotetraploid Wright–Fisher population

Consider a monoecious population of $N \ge 1$ autotetraploid individuals with tetrasomic inheritance, nonoverlapping generations and no recombination or double reduction: an individual carrying four distinct alleles at the locus produces each of the $\binom{4}{2} = 6$ gamete types with equal probability, and each of the $N$ offspring is formed by two gametes drawn uniformly with replacement from the gametes of the parental generation.

Track two distinct genetic lineages backwards in time through the three states $1$ (the two lineages are two distinct copies of one individual, all six pairs of its four copies equally likely, that is, the second sampled without replacement after the first), $2$ (they lie in different individuals) and $3$ (they have coalesced). The one-generation transition matrix is

$$P = \begin{pmatrix} \tfrac{1}{3} + \tfrac{1}{2N} & \tfrac{2}{3}\left(1 - \tfrac{1}{N}\right) & \tfrac{1}{6N} \\[2pt] \tfrac{3}{4N} & 1 - \tfrac{1}{N} & \tfrac{1}{4N} \\[2pt] 0 & 0 & 1 \end{pmatrix},$$

with state $3$ absorbing. For $N = 1$ the second row is formal, since two lineages cannot then lie in different individuals. In particular a within-individual pair coalesces in one generation with probability $P_{1,3} = 1/(6N)$, and a between-individual pair with probability $P_{2,3} = 1/(4N)$.

## Remarks

The source's claims beyond the statement above. Independent uniform parental draws agree with probability $1/N$, so each individual is produced by selfing with this probability. Each gamete carries two distinct parental copies of the locus. Because of this added structure, and unlike in the diploid monoecious case, which reduces to a haploid population, sampled chromosomes are not exchangeable for $N \ge 2$: the probability that two lineages coalesce in the previous generation depends on how they are grouped into individuals. It is $1/(6N)$ for two lineages within one individual and $1/(4N)$ for lineages in different individuals (Arnold, Bomblies and Wakeley, Theory, opening and "Sample size of two chromosomes").

## Expansion

For the within-individual pair, coalescence in the previous generation requires that the two lineages came from different gametes (probability $2/3$), that those gametes came from the same parent (probability $1/N$) and that they trace to the same parental chromosome (probability $1/4$), giving $P_{1,3} = (2/3)(1/N)(1/4) = 1/(6N)$; this reproduces Wright's factor $5/6$ for the decay of the proportion of unlike pairs of genes under complete selfing in autotetraploids. For the between-individual pair one sums over all patterns of shared ancestry that can make the two lineages identical by descent, which after simplification gives $P_{2,3} = 1/(4N)$. The remaining entries follow from the same conditioning, and each row sums to one. Two lineages that came from the same gamete cannot coalesce in the immediately preceding generation when double reduction is excluded, which is exactly the failure of exchangeability.

## Sources

- B. Arnold, K. Bomblies, J. Wakeley, "Extending coalescent theory to autotetraploids", *Genetics* 192 (2012), 195–204, <https://doi.org/10.1534/genetics.112.140582> (PMC3430536). Theory, "Sample size of two chromosomes".
