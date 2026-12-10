# SCoJ #Median is in FL

This page is about the complexity of counting medians in the Single Cut or Join model. A median is a genome that minimizes the total distance to a given collection of at least three genomes, and the question is how much space the count needs.

**Genomes and operations.** A genome is an edge-labeled directed graph in which every label (gene) is unique and every vertex has total degree $1$ or $2$; it is a disjoint union of linear and circular chromosomes. Degree-$2$ vertices are *adjacencies* (two gene extremities joined) and degree-$1$ vertices are *telomeres*. The elementary operations of the **Single Cut or Join (SCoJ)** model are: (i) a *cut* of an adjacency $ab$ into telomeres $a$, $b$; (ii) a *join* of telomeres $a$, $b$ into an adjacency. For genomes $G_1, G_2$ on the same genes, $d(G_1,G_2)$ is the minimum number of operations that transform $G_1$ into $G_2$. A *median* of $k \ge 3$ genomes $G_1,\dots,G_k$ on the same genes is a genome $G$ that minimizes $\sum_i d(G_i, G)$, and **#Median** asks for the number of medians.

**Complexity class.** A logspace transducer is a deterministic Turing machine with a read-only input tape, a work tape of $O(\log n)$ cells, and a write-only output tape whose head never moves left. $\mathsf{FL}$ is the class of functions computable by a logspace transducer. $\mathsf{FP}$ is the class of functions computable in polynomial time.

**Theorem.** In the SCoJ model, **#Median**, counting all medians of a collection of genomes, is in $\mathsf{FL}$ (computable in logarithmic space). This improves the earlier polynomial-time bound ($\mathsf{FP}$).

## Expansion

For SCoJ, the distance is governed by the symmetric difference of the adjacency sets, and the median-counting argument is refined so that it runs in logarithmic space.

## Sources

- Lora Bailey, Heather Smith Blake, Garner Cochran, Nathan Fox, Michael Levet, Reem Mahmoud, Elizabeth Matson, Inne Singgih, Grace Stadnyk, Xinyi Wang and Alexander Wiedemann, "Complexity and Enumeration in Models of Genome Rearrangement", arXiv:2305.01851 (2023), Section 1, Theorem 1.3, <https://doi.org/10.48550/arXiv.2305.01851>.
