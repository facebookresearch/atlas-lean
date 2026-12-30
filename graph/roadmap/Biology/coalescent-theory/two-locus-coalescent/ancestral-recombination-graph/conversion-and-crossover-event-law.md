# Time and type of the next ancestral event with conversion and crossover

Consider the coalescent prior of Padhukasahasram and Rannala with uniform population rates $\rho\ge 0$ for crossing over and $\gamma\ge 0$ for gene conversion across $L\ge 1$ gaps. Count all pairwise mergers but only recombinations that split a lineage's ancestral markers. Time is scaled so that each pair merges at rate $1$.

Given the current $k\ge 2$ lineages, let $A_i\subseteq\{1,\ldots,L+1\}$ be the nonempty set of ancestral marker positions of lineage $i$. Write $a_i=\min A_i$ and $b_i=\max A_i$. The fraction of gaps spanned by this lineage is $f_i=(b_i-a_i)/L$.

Use the [finite window for informative conversions](informative-gene-conversion.md) with mean tract length $m\ge 1$. For $j\in J_i=\mathbb Z\cap[a_i-50m,b_i]$, let $p_{ij}$ be the probability that a tract starting at gap $j$ separates $A_i$ into two nonempty groups.

The total population rate parameters for informative crossovers and conversions, respectively, are

$$
\rho_t=\sum_{i=1}^k \rho f_i,\qquad
\gamma_t=\sum_{i=1}^k\sum_{j\in J_i}\frac{\gamma}{L}p_{ij}.
$$

The prior assigns the next event an exponential waiting time of rate

$$
R=\binom{k}{2}+\frac{\rho_t}{2}+\frac{\gamma_t}{2}.
$$

Independently of this wait, the event is a merger, a crossover or a conversion with respective probabilities

$$
\frac{\binom{k}{2}}{R},\qquad \frac{\rho_t}{2R},\qquad \frac{\gamma_t}{2R}.
$$

Given a merger, the pair is uniform among the unordered pairs of lineages.

## Depends on

- [Ancestral material in the coalescent with recombination](../coalescent-with-recombination-ancestral-material.md)
- [Start and length of an informative gene conversion](informative-gene-conversion.md)

## Proof depends on

- [Competing exponential clocks](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/competing-exponential-clocks.md)

## Sources

- B. Padhukasahasram and B. Rannala, *Bayesian Population Genomic Inference of Crossing Over and Gene Conversion*, Genetics 189 (2011), 607–619, Materials and Methods, “Propose new waiting times between events in the graph” (informative rates) and “Coalescent prior density for a genealogy” (waiting-time, event-type and pair factors). <https://pmc.ncbi.nlm.nih.gov/articles/PMC3189816/>
