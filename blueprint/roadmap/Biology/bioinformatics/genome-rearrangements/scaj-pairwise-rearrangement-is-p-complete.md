# SCaJ Pairwise Rearrangement is #P-complete

This page is about the counting complexity of Pairwise Rearrangement in the Single Cut-and-Join model. It asks how hard it is to count the most parsimonious scenarios that transform one genome into another genome on the same genes.

**Genomes and operations.** A genome is an edge-labeled directed graph in which every label (gene) is unique and every vertex has total degree $1$ or $2$; it is a disjoint union of linear and circular chromosomes. Degree-$2$ vertices are *adjacencies* (two gene extremities joined) and degree-$1$ vertices are *telomeres*. The elementary operations are: (i) a *cut* of an adjacency $ab$ into telomeres $a$, $b$; (ii) a *join* of telomeres $a$, $b$ into an adjacency; (iii) a *cut-join*, replacing adjacency $ab$ and telomere $c$ by adjacency $ac$ and telomere $b$. The **Single Cut-and-Join (SCaJ)** model allows (i)–(iii), but not the double-cut-join, which replaces adjacencies $ab$, $cd$ by $ac$, $bd$. For genomes $G_1, G_2$ on the same genes, $d(G_1,G_2)$ is the minimum number of operations, a *most parsimonious scenario* realizes it, and $\#\mathrm{MPS}(G_1,G_2)$ counts them.

**Counting complexity.** $\#\mathsf{P}$ is the class of functions $f:\{0,1\}^*\to\mathbb{N}$ for which there is a nondeterministic Turing machine $M$ that runs in polynomial time such that $f(x)$ is the number of accepting computations of $M$ on input $x$. A polynomial-time Turing reduction from $f$ to $g$ is a polynomial-time oracle Turing machine that computes $f$ when its oracle is $g$. A function is $\#\mathsf{P}$-complete under these reductions when it is in $\#\mathsf{P}$ and every function in $\#\mathsf{P}$ has such a reduction to it.

**Theorem.** In the SCaJ model, **Pairwise Rearrangement**, which asks for $\#\mathrm{MPS}(G_1,G_2)$, is $\#\mathsf{P}$-complete under polynomial-time Turing reductions.

## Expansion

The adjacency graph $A(G_1,G_2)$ has one vertex per adjacency or telomere of each genome and an edge for each shared extremity. Its components are paths ($W$-, $M$-, $N$-shaped) and even cycles (crowns), and each operation on $G_1$ acts locally on these components. Sorting scenarios interleave independent sorting traces of the components. Under SCaJ, the cut-join operation lets crowns be sorted jointly, which produces a sum over set partitions of the crowns. Hardness is shown by a polynomial-time Turing reduction from Multiset-Equal-Partition (itself shown $\#\mathsf{P}$-hard from Multiset-Partition): crown sizes encode the multiset, and the partition sum in the all-crowns formula exposes the count of equal partitions.

## Sources

- Lora Bailey, Heather Smith Blake, Garner Cochran, Nathan Fox, Michael Levet, Reem Mahmoud, Elizabeth Matson, Inne Singgih, Grace Stadnyk, Xinyi Wang and Alexander Wiedemann, "Complexity and Enumeration in Models of Genome Rearrangement", arXiv:2305.01851 (2023), Section 1, Theorem 1.1, <https://doi.org/10.48550/arXiv.2305.01851>.
