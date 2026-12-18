# Hamming-shifting graph and multi-minimizer edge detection

**Graph.** For a set $R_S=\{r_1,\dots,r_m\}$ of distinct reads, the **mismatching distance** of $r_i,r_j$ is their Hamming distance when they are aligned without shift, and otherwise the number of mismatches in their overlap plus the (nonzero) shift offset. The Hamming-shifting graph $G_{HaS}(d,R_S)$ joins $r_i\ne r_j$ when this distance is at most $d$; nodes are labelled by duplicate counts and edges by the mismatching bases. Allowing only zero shifts gives the Hamming graph. For compression, edges are weighted by $w=3m_b+o_b$ ($m_b$ mismatches in the overlap, $o_b$ offset bases), each read is encoded against its parent in a minimum spanning forest (Kruskal), and only the root reads are stored in full.

**Edge detection by minimizers.** For each chosen length $k_i$, the procedure groups reads by their smallest $k_i$-mer under a common order and compares nearby reads within each group. It also builds groups using the largest $k_i$-mer. A shared $k_i$-mer provides a substring that can anchor alignment within a group (Liu and Li, Materials and methods, subsections "Definitions of minimizers and maximizers" and "Efficient detection of weight-lightest edges", pp. 4–5).

## Remarks

The source's claims beyond the statement above. For two reads of length $L$ whose best alignment shifts by $s$ bases and has $t_i$ differing aligned $k_i$-mer windows, Liu and Li report $((L-k_i+1-s-t_i)/(L-k_i+1))^2$ as the shared-minimizer probability (Results, Hypothesis 1 and Corollary 1). Their estimate for detection in at least one round uses those per-round probabilities and assumes independence across rounds (Proposition 1).

## Sources

- Y. Liu and J. Li, "Hamming-shifting graph of genomic short reads: efficient construction and its application for compression", PLOS Computational Biology 17(7) (2021) e1009229, <https://doi.org/10.1371/journal.pcbi.1009229>, PMCID PMC8321399. Graph definition; Materials and methods, subsections "Definitions of minimizers and maximizers" and "Efficient detection of weight-lightest edges", pp. 4–5; Results, Hypothesis 1, Corollary 1 and Proposition 1, p. 8.
