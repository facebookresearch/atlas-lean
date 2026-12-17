# Selective-phase lineage events in a recurrent-mutation sweep

Consider a constant-size haploid population in which the ancestral allele $b$ has fitness $1$ and the favored allele $B$ has fitness greater than $1$. At the selected site, mutation can change $b$ to $B$ with a constant positive probability per generation; reverse mutation is excluded. The selective phase begins at the earliest origin of a $B$ copy ancestral at the selected site to a copy in the fixation generation. It ends at fixation, the first generation in which all copies carry $B$.

Fix an integer $n\ge 1$ and label the chromosomes sampled at fixation by $1,\ldots,n$. Trace one site, either the selected site itself or a linked neutral site. A state is a partition of the sample labels into nonempty blocks, together with a background label $b$ or $B$ for each block. A block consists of the sample labels descending from one current ancestral lineage at the traced site; its background is the allele at the selected site on that lineage's chromosome. Initially the blocks are singletons and all backgrounds are $B$.

The elementary backward transitions during the selective phase are as follows:

- Coalescence replaces two distinct blocks with the same background by their union, with that same background.
- Mutation changes the background of one block from $B$ to $b$ without changing its members.
- When the traced site is a linked neutral site with positive recombination probability between it and the selected site, recombination switches one block's background from $B$ to $b$ or from $b$ to $B$ without changing its members. There is no such switch when tracing the selected site itself.

Each update leaves all other blocks and backgrounds unchanged. These rules specify elementary state changes, not their probabilities or a one-generation transition kernel.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. S. Pennings and J. Hermisson, “Soft Sweeps III: The Signature of Positive Selection from Recurrent Mutation,” PLoS Genetics 2 (2006), e186, doi:10.1371/journal.pgen.0020186, Methods and Simulations of Positive Selection, pp. 1999–2000.
