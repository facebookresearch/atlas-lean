# Packing sweep yields an s–t edge path cover

This page is about the output of the cut-by-cut packing sweep over a splicing graph. It asks which paths the transcript fragments trace once every vertex has been processed, and which junctions those paths account for.

Let $G = (V, E)$ be a splicing graph: a finite directed acyclic graph with an added source $s$ and sink $t$, such that every vertex lies on some $s$–$t$ path, and with an edge weight $w(e) > 0$ equal to the number of reads spanning junction $e$. Fix a topological order $v_1 = s, v_2, \dots, v_{|V|} = t$. A cut is a set $I_i = \{(v_a, v_b) \in E : a \le i < b\}$ of the edges crossing the gap between positions $i$ and $i + 1$, for $1 \le i < |V|$. Treat each edge as a bin of capacity $c = w(e)$ and each current transcript fragment as an item of size equal to the depth it carries. Moving from one cut to the next across a vertex with $m$ incoming edges and $n$ items on its outgoing edges, the items are assigned to the incoming edges so that each item goes to exactly one bin and every bin gets at least one item, by a 0–1 quadratic program that penalizes the squared mismatch between each bin's capacity and the total size of its items. When $m > n$ (a "trap" vertex) the roles of items and bins are swapped, and every previously filled bin keeps at least as many items as before.

**Proposition.** Linking each assigned item to its bin extends the fragments by one vertex; sweeping cut by cut, alternating direction at trap vertices, produces a set of $s$–$t$ paths covering all edges.

## Expansion

Before packing, a vertex whose out-weight exceeds its in-weight by a user-set ratio receives an extra edge from $s$ (and symmetrically to $t$), so isoform starts and ends inside the graph are represented.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen, X. Huang, "BinPacker: packing-based de novo transcriptome assembly from RNA-seq data", PLoS Computational Biology 12 (2016) e1004772, Methods, introduction and Section 4 ("Recovery of an optimal set of full-length transcripts"), <https://doi.org/10.1371/journal.pcbi.1004772> (PMC4760927).
