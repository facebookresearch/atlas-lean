# ARG-Needle threading instruction

Suppose an ancestral recombination graph (ARG) contains haploid samples $1,\ldots,n$, with $n\ge 1$. A **threading instruction** for sample $n+1$ on a genomic interval $[a,b)$ assigns to each position $x$ a pair $(i(x),T(x))$: an existing sample $i(x)\in\{1,\ldots,n\}$ and a time $T(x)>0$ at which to join its ancestral lineage.

At the observed sites the inputs are regional shortlists and pairwise time estimates. Genotype hashing compares the new sample with existing samples by runs of matching blocks of sites, allowing a specified number of mismatching blocks. Let $C_x\subseteq\{1,\ldots,n\}$ be the shortlist returned for the region containing site $x$. Assume $1\le |C_x|\le K$ at every site, where $K$ caps the number of candidates per region.

For each $i\in C_x$, the ascertained sequentially Markovian coalescent (ASMC) model gives a posterior distribution for the time to the most recent common ancestor of $i$ and $n+1$ at $x$. Write $m_i(x)>0$ for the posterior mean and $h_i(x)$ for a time bin of greatest posterior probability.

Choose a sample minimizing the posterior mean, breaking ties arbitrarily:

$$i(x)\in\operatorname*{arg\,min}_{i\in C_x} m_i(x).$$

Partition the ordered sites into maximal consecutive runs on which the pair $(i(x),h_{i(x)}(x))$ is constant. For every site $x$ in a run $B$, set

$$T(x)=\frac{1}{|B|}\sum_{y\in B}m_{i(y)}(y).$$

Thus the minimum at a site selects the lineage, while the mean over the run sets the joining time.

## Depends on

- [Genome ARGs: interval-annotated inheritance graphs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)
- [ASMC hidden Markov model for pairwise coalescence times](../ascertained-sequentially-markovian-coalescent/asmc-hidden-markov-model-for-pairwise-coalescence-times.md)

## Sources

- B. C. Zhang, A. Biddanda, Á. F. Gunnarsson, F. Cooper and P. F. Palamara, [*Biobank-scale inference of ancestral recombination graphs enables genealogical analysis of complex traits*](https://pmc.ncbi.nlm.nih.gov/articles/PMC10181934/), Nature Genetics 55 (2023), 768–776 (PMC10181934.1), Methods, ARG-Needle and ASMC-clust algorithms, steps 1–3; Supplementary Note 1, pp. 7–10 (regional shortlists, ASMC summaries and threading instruction).
