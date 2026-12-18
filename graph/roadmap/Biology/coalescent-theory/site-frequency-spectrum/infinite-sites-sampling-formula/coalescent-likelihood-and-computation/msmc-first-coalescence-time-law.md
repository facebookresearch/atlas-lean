# The first-coalescence time law at constant population size

At a fixed locus, sample $M\ge2$ haplotypes at the same time from a single population of constant effective size $N_0>0$. Measure backward time from sampling in units of $2N_0$ generations. In the constant-size Kingman coalescent, the first merger is specified by assigning mutually independent rate-one exponential waiting times to the $\binom{M}{2}$ unordered pairs of sampled lineages and merging the pair with the shortest waiting time. The time $T$ to this merger is exponential with rate $\binom{M}{2}$: for $u\ge0$,

$$
\Pr(T>u)=\exp\!\left(-\binom{M}{2}u\right).
$$

Its mean in these units is $2/(M(M-1))$.

For a varying coalescence rate, see the [general first-coalescence time law](../../../genomic-inference-of-genealogies-and-demography/msmc-first-coalescence-and-cross-coalescence/msmc-first-coalescence-hidden-markov-model.md) in the hidden-state model.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Schiffels and R. Durbin, Inferring human population size and separation history from multiple genome sequences, Nat. Genet. 46 (2014), 919–925, doi:10.1038/ng.3015, opening discussion, first-coalescence mean; Online Methods, Parameter Inference, exponential time-grid quantiles.
