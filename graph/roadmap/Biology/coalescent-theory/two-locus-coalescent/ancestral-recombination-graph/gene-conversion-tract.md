# Gene conversion on ancestral material

Number the sites of a sequence from $1$ to $L+1$, where $L\ge 1$ is an integer. Gap $j$ follows site $j$. In the uniform model with population gene-conversion parameter $\gamma\ge 0$, the population-scaled initiation rate per gap is $\gamma/L$, before the factor $1/2$ in the coalescent clock.

At an initiation, draw the tract length $Z$ in base pairs from the positive geometric law with mean $m\ge 1$. With $q=1/m$ and the convention $0^0=1$, its masses are

$$
\Pr(Z=z)=q(1-q)^{z-1},\qquad z=1,2,\ldots .
$$

A tract of length $z$ starting at gap $j$ covers the sites $j < x\le j+z$. Allow starts to the left of the sequence as well as at its $L$ internal gaps. The length law applies before restricting attention to the ancestral sites.

Trace a lineage carrying ancestral material at a nonempty set of sites $A\subseteq\{1,\ldots,L+1\}$ backwards. The material at $B=\{x\in A:j < x\le j+z\}$ goes to one parent and the material at $A\setminus B$ to the other. If both sets are nonempty, track $B$ as a new, independent lineage. Any ancestral material on the two flanks stays together. A crossover instead separates the material on opposite sides of one gap.

## Depends on

- [Ancestral material in the coalescent with recombination](../coalescent-with-recombination-ancestral-material.md)
- [Geometric number of trials](../../../../Probability/distributions/discrete/geometric-distribution/geometric-trials-pmf.md)

## Proof depends on

- [Normalization of the geometric law](../../../../Probability/distributions/discrete/geometric-distribution/has-sum-geometric-trials-pmf.md)
- [Mean of the geometric law](../../../../Probability/distributions/discrete/geometric-distribution/has-sum-mul-geometric-trials-pmf.md)

## Sources

- B. Padhukasahasram and B. Rannala, *Bayesian Population Genomic Inference of Crossing Over and Gene Conversion*, Genetics 189 (2011), 607–619, Materials and Methods, opening paragraph (gaps, orientation and length law) and “Propose new waiting times between events in the graph” (rate convention). <https://pmc.ncbi.nlm.nih.gov/articles/PMC3189816/>
- F. Baumdicker et al., *Efficient ancestry and mutation simulation with msprime 1.0*, Genetics 220 (2022), iyab229, “Recombination” and “Gene conversion”, first paragraph of each (the two ancestral splits). <https://pmc.ncbi.nlm.nih.gov/articles/PMC9176297/>
