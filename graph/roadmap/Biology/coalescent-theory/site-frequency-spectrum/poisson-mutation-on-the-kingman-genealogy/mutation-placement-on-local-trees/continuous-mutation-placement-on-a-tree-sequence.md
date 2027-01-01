# Continuous mutation placement on a tree sequence

Fix a tree sequence with real genomic positions. Each edge connects a child at time $s$ to a parent at time $t>s$ over a genomic interval $[a,b)$ with $a<b$. Times are measured backwards. Split the interval at changes of the piecewise constant mutation rate.

On a piece $[u,v)\subseteq[a,b)$ with rate $\mu\ge 0$ per unit of genomic length per unit of time, the placement law is as follows:

- Draw a count $N\sim\operatorname{Poisson}(\mu(v-u)(t-s))$.
- Given $N$, draw $N$ independent pairs of genomic position and mutation time. Each pair has the product of the uniform laws on $[u,v)$ and $[s,t)$.

Use independent draws across edges and rate pieces. This specifies positions and times, not the ancestral or derived alleles.

## Depends on

- [Tree sequence tables](../../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/tables.md)
- [Valid tree sequence tables](../../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/is-valid.md)
- [The Poisson kernel](../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/poisson-measure-kernel.md)

## Proof depends on

None.

## Related results

- [The Poisson law with mean zero](../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/poisson-measure-zero.md)
- [Infinite-sites mutation on a finite genealogy](../branch-mutation-kernel.md)

## Sources

- F. Baumdicker et al., [*Efficient ancestry and mutation simulation with msprime 1.0*](https://pmc.ncbi.nlm.nih.gov/articles/PMC9176297/), Genetics 220(3) (2022), iyab229, Appendix, “Mutation generation”, first two paragraphs, for the Poisson placement model on edge intervals, before allele assignment.
