# Bridging out stable vertices of singleton genes

An exact search for the DCJ-Indel-Exemplar or DCJ-Indel-Matching distance changes edges of the breakpoint graph as it fixes duplicated genes. This page asks which vertices such changes can never touch, and whether those vertices can be left out of the graph that the search examines.

**Setting.** Genomes $\Gamma$ and $\Pi$ are sets of linear or circular chromosomes written as strings of signed genes. The *breakpoint graph* (BPG) has two vertices per gene $a$, its head $a_h$ and tail $a_t$, and two edge types: the adjacencies of $\Gamma$ and the adjacencies of $\Pi$. Telomeres of linear chromosomes attach to a special CAP vertex. With duplicated gene families, there are two standard ways to resolve duplicates.

- **DCJ-Indel-Exemplar distance:** for each gene family keep exactly one occurrence in each genome and delete the rest. The distance is the minimum DCJ-indel distance over all such *exemplar* string pairs.
- **DCJ-Indel-Matching distance:** match the occurrences of each family one-to-one across the genomes and relabel the matched copies as distinct genes. The distance is the minimum DCJ-indel distance over all such *matchings*.

The vertices of a gene family with several copies have degree more than one in the BPG, and once an exemplar or matching is fixed, only edges at such vertices change. A gene whose family has one copy can still have a copy of a duplicated gene as a neighbour, and then its edge to that neighbour changes with the choice. So, on this page, a *singleton gene* is a gene whose family has only one copy and whose two vertices are joined, by every BPG edge at them, only to vertices of genes with one copy or to the CAP vertex. A vertex is *stable* if its incident edges are the same under every exemplar or matching choice, and *dynamic* otherwise. To *bridge out* a stable vertex is to leave it, with its edges, out of the graph that the search examines, and to keep its edges fixed in every solution.

**Lemma.** Vertices of singleton genes are stable under every exemplar or matching choice, so they can be bridged out, leaving a smaller graph on the dynamic vertices only.

## Expansion

Both resolutions of duplicates, deletion (exemplar) and relabeling (matching), become searches over local edge choices at irregular vertices, that is, vertices that do not meet exactly one edge of each type.

## Sources

- Z. Yin, J. Tang, S. W. Schaeffer, D. A. Bader, "Exemplar or Matching: Modeling DCJ Problems with Unequal Content Genome Data", arXiv:1705.06559 (2017). <https://doi.org/10.48550/arXiv.1705.06559> — Section 3.2 (Optimization Methods), unnumbered paragraph "Adopting Morph Graph Methods to Condense BPG".
