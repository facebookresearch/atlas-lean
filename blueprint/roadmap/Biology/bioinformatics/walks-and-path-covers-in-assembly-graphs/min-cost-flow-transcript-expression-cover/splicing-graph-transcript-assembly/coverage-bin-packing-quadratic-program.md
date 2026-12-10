# Coverage bin-packing quadratic program

This page defines the optimization problem that assigns transcript fragments to splicing junctions at one vertex of a splicing graph. It applies when the sweep moves from one cut to the next and the vertex has at least as many items on its outgoing edges as it has incoming edges.

Let $G = (V, E)$ be a splicing graph: a finite directed acyclic graph with an added source $s$ and sink $t$, such that every vertex lies on some $s$–$t$ path, and with an edge weight $w(e) > 0$ equal to the number of reads spanning junction $e$. Fix a topological order $v_1 = s, v_2, \dots, v_{|V|} = t$. A cut is a set $I_i = \{(v_a, v_b) \in E : a \le i < b\}$ of the edges crossing the gap between positions $i$ and $i + 1$, for $1 \le i < |V|$. Treat each edge as a bin of capacity $c = w(e)$ and each current transcript fragment as an item of size equal to the depth it carries.

**Definition.** When moving from one cut to the next across a vertex with $m$ incoming edges (capacities $c_1, \dots, c_m$) and $n \ge m$ items $w_1, \dots, w_n$ on its outgoing edges, items are assigned to incoming edges by the 0–1 quadratic program

$$\min_{x} \sum_{i=1}^{m} \Bigl(c_i - \sum_{j=1}^{n} w_j x_{ij}\Bigr)^2 \quad \text{s.t.} \quad \sum_{i=1}^{m} x_{ij} = 1 \ \forall j, \qquad \sum_{j=1}^{n} x_{ij} \ge 1 \ \forall i, \qquad x_{ij} \in \{0, 1\},$$

where $x_{ij} = 1$ if item $j$ is packed into incoming edge (bin) $i$, and $x_{ij} = 0$ otherwise. Each item goes to exactly one bin and every bin gets at least one item, so every junction is explained by at least one transcript; unlike classical bin packing, a bin may be over- or under-filled and the objective penalizes the squared mismatch.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen, X. Huang, "BinPacker: packing-based de novo transcriptome assembly from RNA-seq data", PLoS Computational Biology 12 (2016) e1004772, Methods, Section 3, Step 3, Equation (1), <https://doi.org/10.1371/journal.pcbi.1004772> (PMC4760927).
