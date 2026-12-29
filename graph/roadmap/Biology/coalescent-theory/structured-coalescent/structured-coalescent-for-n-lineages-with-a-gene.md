# Structured coalescent for n lineages with a general migration matrix

Let there be $d$ demes with relative sizes $c_1, \dots, c_d > 0$ and raw per-generation backward migration probabilities $q_{ij} \ge 0$, $i \ne j$. With $M$ the number of gene copies in the reference population, set the scaled parameters $m_{ij} = 2M q_{ij}$. In time units of $M$ generations:

- each lineage moves from deme $i$ to deme $j$ at rate $m_{ij}/2 = M q_{ij}$;
- each pair of lineages in deme $i$ coalesces at rate $1/c_i$.

The structured coalescent of $n$ lineages is the continuous-time Markov chain with these rates on partitions of $[n]$ whose blocks carry deme labels. It lumps to the chain of the numbers of lineages in each deme. Eventual coalescence needs the migration to be irreducible.

In the island model, $q_{ij} = m/(d - 1)$ for $i \ne j$; then $M_{\mathrm{mig}} = 4Nm = 2Mm$ for $N$ diploid individuals, each lineage migrates to each other deme at rate $M_{\mathrm{mig}}/(2(d - 1))$, and its total migration rate is $M_{\mathrm{mig}}/2$, as in [the island model's mean coalescence times](mean-coalescence-time.md).

## Depends on

- [Set partitions of a labeled sample](../partition-valued-kingman-coalescent/sample-partition.md)
- [Partition obtained by merging two blocks](../partition-valued-kingman-coalescent/is-merge.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Hitting time of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)
- [Irreducible stochastic matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Closed-form mean coalescence times in the island model](mean-coalescence-time.md)

## Proof depends on

- [Number of fixed-cardinality subsets](../../../SetTheory/finite-sets/card-powerset-card.md)
- [Strong lumpability onto the image of a finite Markov chain](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md)
- [Rate matrix of Kingman's partition-valued coalescent](../partition-valued-kingman-coalescent/partition-rate.md)
- [Transition rates of the two-lineage structured coalescent](rate.md)

## Expansion

1. The rate matrix on deme-labelled partitions and its intertwining with the rate matrix on attainable vectors of lineage counts by deme.
2. The relation between irreducibility of backward migration and almost sure finiteness of the time to a single block for a nonempty sample.
3. Agreement with Kingman's partition rates for $d = 1$ and $c_1 = 1$, and with the two-lineage pair-state rates in the symmetric island model for $d \ge 2$ and all $c_i = 1$, with migration rate $M_{\mathrm{mig}}/(2(d - 1))$ per lineage to each other deme.

## Sources

- M. Notohara, The coalescent and the genealogical process in geographically structured population, *J. Math. Biol.* 29 (1990), 59–75, <https://pubmed.ncbi.nlm.nih.gov/2277236/> (general structured coalescent).
- J. Wakeley, *Coalescent Theory: An Introduction*, Roberts and Company (2009), Chapter 5.
