# Trap-vertex bin-packing quadratic program

This page defines the variant of the coverage bin-packing program that the sweep over a splicing graph uses at a vertex that has more incoming edges than there are items on its outgoing edges.

Let $G = (V, E)$ be a splicing graph: a finite directed acyclic graph with an added source $s$ and sink $t$, such that every vertex lies on some $s$–$t$ path, and with an edge weight $w(e) > 0$ equal to the number of reads spanning junction $e$. Fix a topological order $v_1 = s, v_2, \dots, v_{|V|} = t$. Treat each edge as a bin of capacity $c = w(e)$ and each current transcript fragment as an item of size equal to the depth it carries. Consider a vertex with $m$ incoming edges and $n$ items on its outgoing edges.

**Definition.** When $m > n$ (a "trap" vertex) the roles of items and bins are swapped, with the constraint that every previously filled bin keeps at least as many items as before. That is, the $m$ incoming edges give $m$ new items, of sizes $w_1, \dots, w_m$ equal to their weights, and the $k$ edges going out of the vertex are the bins, with capacities $c_1, \dots, c_k$. The items are assigned by

$$\min_{x} \sum_{i=1}^{k} \Bigl(c_i - \sum_{j=1}^{m} w_j x_{ij}\Bigr)^2 \quad \text{s.t.} \quad \sum_{i=1}^{k} x_{ij} = 1 \ \forall j, \qquad \sum_{j=1}^{m} x_{ij} \ge n_i \ \forall i, \qquad x_{ij} \in \{0, 1\},$$

where $x_{ij} = 1$ if new item $j$ is packed into outgoing edge (bin) $i$ and $x_{ij} = 0$ otherwise, and $n_i$ is the number of items that bin $i$ held before.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen, X. Huang, "BinPacker: packing-based de novo transcriptome assembly from RNA-seq data", PLoS Computational Biology 12 (2016) e1004772, Methods, Section 3, Step 3, Equation (2), <https://doi.org/10.1371/journal.pcbi.1004772> (PMC4760927).
