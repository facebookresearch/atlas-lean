# SCaJ pairwise rearrangement is #P-complete

This page is about the counting complexity of pairwise genome rearrangement in the Single Cut-and-Join (SCaJ) model. It asks how hard it is to count the shortest sequences of cuts, joins and cut-joins that transform one genome into another genome on the same genes.

**Genomes and operations.** A genome is an edge-labeled directed graph in which every label (gene) is unique and every vertex has total degree $1$ or $2$; it is a disjoint union of linear and circular chromosomes. Degree-$2$ vertices are *adjacencies* (two gene extremities joined) and degree-$1$ vertices are *telomeres*. The elementary operations of the **Single Cut-and-Join (SCaJ)** model are: (i) a *cut* of an adjacency $ab$ into telomeres $a$, $b$; (ii) a *join* of telomeres $a$, $b$ into an adjacency; (iii) a *cut-join*, replacing adjacency $ab$ and telomere $c$ by adjacency $ac$ and telomere $b$. For genomes $G_1, G_2$ on the same genes, $d(G_1,G_2)$ is the minimum number of operations that transform $G_1$ into $G_2$, a *most parsimonious scenario* is a sequence of $d(G_1,G_2)$ operations that realizes it, and $\#\mathrm{MPS}(G_1,G_2)$ counts them. **Pairwise Rearrangement** is the problem that takes $G_1$ and $G_2$ as input and asks for $\#\mathrm{MPS}(G_1,G_2)$.

**Counting complexity.** A function $f$ from binary strings to the natural numbers is in $\#\mathsf{P}$ if there is a non-deterministic Turing machine $M$ that runs in polynomial time such that $f(x)$ is the number of accepting computations of $M$ on input $x$. A *polynomial-time Turing reduction* from $f$ to $g$ is a polynomial-time oracle Turing machine that computes $f$ when it can query the value of $g$ on any string it writes down, each query taking one step. A function is *$\#\mathsf{P}$-complete under polynomial-time Turing reductions* if it is in $\#\mathsf{P}$ and every function in $\#\mathsf{P}$ has a polynomial-time Turing reduction to it.

**Theorem.** In the SCaJ model, **Pairwise Rearrangement**, which asks for $\#\mathrm{MPS}(G_1,G_2)$, is $\#\mathsf{P}$-complete under polynomial-time Turing reductions.

## Expansion

The adjacency graph $A(G_1,G_2)$ has one vertex per adjacency or telomere of each genome and an edge for each shared extremity. Its components are paths ($W$-, $M$-, $N$-shaped) and even cycles (crowns), and each operation on $G_1$ acts locally on these components. Sorting scenarios interleave independent sorting traces of the components. Under SCaJ, the cut-join operation lets crowns be sorted jointly, which produces the partition sum.

The key enumeration step concerns adjacency graphs made only of *crowns* (even cycles of the adjacency graph $A(G_1,G_2)$). For crowns $C_1,\dots,C_q$ of sizes $c_1,\dots,c_q$, $\#\mathrm{MPS}$ has an explicit sum over set partitions of the crowns. Each term is a multinomial coefficient times $2^{d+q-3k}\prod_i c_i$ times rising-factorial factors, where $d = d(G_1,G_2)$ and $k$ is the number of parts. For a single non-trivial crown of size $c$, the number of sorting traces is $c\cdot 2^{c-1}$.

Hardness is shown by a polynomial-time Turing reduction from Multiset-Equal-Partition (itself shown $\#\mathsf{P}$-hard from Multiset-Partition): crown sizes encode the multiset, and the partition sum in the all-crowns formula exposes the count of equal partitions.

## Sources

- Lora Bailey, Heather Smith Blake, Garner Cochran, Nathan Fox, Michael Levet, Reem Mahmoud, Elizabeth Matson, Inne Singgih, Grace Stadnyk, Xinyi Wang and Alexander Wiedemann, "Complexity and Enumeration in Models of Genome Rearrangement", arXiv:2305.01851 (2023), Theorem 1.1 (Section 1), proved in Section 3, <https://doi.org/10.48550/arXiv.2305.01851>.
