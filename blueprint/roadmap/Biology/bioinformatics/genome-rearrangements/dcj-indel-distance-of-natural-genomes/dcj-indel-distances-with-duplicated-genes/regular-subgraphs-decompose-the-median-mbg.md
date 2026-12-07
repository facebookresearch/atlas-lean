# Regular subgraphs decompose the median MBG

The median problem asks for a genome that is as close as possible to three given genomes under the DCJ-Indel-Exemplar or DCJ-Indel-Matching distance. This page asks whether the subgraph decomposition used for equal-content medians still applies to the multiple breakpoint graph when genes are duplicated.

**Setting.** Genomes are sets of linear or circular chromosomes written as strings of signed genes. Each gene $a$ has two vertices, its head $a_h$ and tail $a_t$, and telomeres of linear chromosomes attach to a special CAP vertex. The adjacencies of a genome are edges between these vertices, one edge type per genome. For two genomes this is the *breakpoint graph* (BPG). For three given genomes, the graph built by the same rule, with three edge types, is the *multiple breakpoint graph* (MBG). With duplicated gene families, distances are resolved in one of two ways.

- **DCJ-Indel-Exemplar distance:** for each gene family keep exactly one occurrence in each genome and delete the rest. The distance is the minimum DCJ-indel distance over all such *exemplar* string pairs.
- **DCJ-Indel-Matching distance:** match the occurrences of each family one-to-one across the genomes and relabel the matched copies as distinct genes. The distance is the minimum DCJ-indel distance over all such *matchings*.

The *median problem* considered here is: given the gene content of a median genome and the gene orders of three input genomes, find adjacencies of the genes of the median genome that minimize the DCJ-Indel-Exemplar (respectively Matching) distance between the median genome and the three input genomes. The adjacencies of the median are a matching on the MBG vertices, the *0-matching*. A vertex is *regular* if it meets exactly one edge of each type, and *irregular* otherwise. Duplicated genes create irregular vertices. A *regular subgraph* is a subgraph that contains only regular vertices. For equal-content genomes, Xu et al. showed that *adequate subgraphs* can be used to decompose the MBG by edge-shrinking operations.

**Lemma.** As long as no irregular vertices are involved, regular subgraphs can be used to decompose the multiple breakpoint graph of the median problem.

## Expansion

This is also the basis of a Lin–Kernighan-style local search for the DCJ-indel median of three genomes.

## Sources

- Z. Yin, J. Tang, S. W. Schaeffer, D. A. Bader, "Exemplar or Matching: Modeling DCJ Problems with Unequal Content Genome Data", arXiv:1705.06559 (2017). <https://doi.org/10.48550/arXiv.1705.06559> — Section 3.3, Lemma 1 (paragraph "Adopting Adequate Sub-graphs to Simplify Problem Space").
