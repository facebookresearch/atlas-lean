# The MSMC no-mutation emission weight

Let $M\ge3$ be the number of phased haplotypes and let $(t,i,j)$ be their local first-coalescence state, with $t>0$ and $1\le i<j\le M$. Let $L\ge0$ be a local estimate of the total length of branches on which one mutation would produce a variant whose less frequent allele is present in exactly one of the $M$ haplotypes. Measure $L$ and $t$ in the same time units, and let $\mu\ge0$ be the mutation rate per site per unit of that time. For an observation in which all $M$ alleles are observed and agree, the MSMC approximate emission weight is

$$
1-\mu\max\{L,Mt\}.
$$

## Depends on

- [MSMC: first-coalescence hidden Markov model](../../../genomic-inference-of-genealogies-and-demography/msmc-first-coalescence-and-cross-coalescence/msmc-first-coalescence-hidden-markov-model.md)

## Proof depends on

None.

## Sources

- S. Schiffels and R. Durbin, Inferring human population size and separation history from multiple genome sequences, Nat. Genet. 46 (2014), 919–925, doi:10.1038/ng.3015, Online Methods, MSMC Model and Emission Rate, singleton-length lower bound and category 1.
