# Counting medians in the SCoJ model is in FL

This page is about the complexity of counting the medians of a collection of genomes in the Single Cut or Join (SCoJ) model of genome rearrangement. It asks how much working space is needed to compute the number of genomes that minimize the total distance to the given genomes.

**Genomes and operations.** A genome is an edge-labeled directed graph in which every label (gene) is unique and every vertex has total degree $1$ or $2$; it is a disjoint union of linear and circular chromosomes. Degree-$2$ vertices are *adjacencies* (two gene extremities joined) and degree-$1$ vertices are *telomeres*. The **Single Cut or Join (SCoJ)** model allows two elementary operations: (i) a *cut* of an adjacency $ab$ into telomeres $a$, $b$; (ii) a *join* of telomeres $a$, $b$ into an adjacency. For genomes $G_1, G_2$ on the same genes, $d(G_1,G_2)$ is the minimum number of operations that transform $G_1$ into $G_2$. A *median* of a collection of $k \ge 3$ genomes $G_1,\dots,G_k$ on the same genes is a genome $G$ that minimizes $\sum_i d(G_i, G)$. **#Median** is the problem of counting all medians of such a collection.

**Logarithmic space.** A *logspace transducer* is a deterministic Turing machine with a read-only input tape, a work tape of which it uses $O(\log n)$ cells on inputs of length $n$, and a write-only output tape whose head never moves left. $\mathsf{FL}$ is the class of functions computable by a logspace transducer.

**Theorem.** In the SCoJ model, **#Median**, counting all medians of a collection of genomes, is in $\mathsf{FL}$ (computable in logarithmic space). This improves the earlier polynomial-time bound.

## Expansion

For SCoJ, the distance is governed by the symmetric difference of the adjacency sets, and the median-counting argument is refined so that it runs in logarithmic space.

## Sources

- Lora Bailey, Heather Smith Blake, Garner Cochran, Nathan Fox, Michael Levet, Reem Mahmoud, Elizabeth Matson, Inne Singgih, Grace Stadnyk, Xinyi Wang and Alexander Wiedemann, "Complexity and Enumeration in Models of Genome Rearrangement", arXiv:2305.01851 (2023), Theorem 1.3 (Section 1), proved in Section 4, <https://doi.org/10.48550/arXiv.2305.01851>.
