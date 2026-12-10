# Linearizing the bin-packing quadratic program

This page is about the 0–1 quadratic program that assigns transcript fragments to splicing junctions at one vertex of a splicing graph. It asks whether that program can be rewritten as a 0–1 integer linear program that a linear solver can handle.

At a vertex with $m$ incoming edges (bins) of capacities $c_1, \dots, c_m$ and $n \ge m$ items of sizes $w_1, \dots, w_n$ on its outgoing edges, items are assigned to incoming edges by the 0–1 quadratic program

$$\min_{x} \sum_{i=1}^{m} \Bigl(c_i - \sum_{j=1}^{n} w_j x_{ij}\Bigr)^2 \quad \text{s.t.} \quad \sum_{i=1}^{m} x_{ij} = 1 \ \forall j, \qquad \sum_{j=1}^{n} x_{ij} \ge 1 \ \forall i, \qquad x_{ij} \in \{0, 1\},$$

where $x_{ij} = 1$ if item $j$ is packed into bin $i$ and $x_{ij} = 0$ otherwise. Expanding the square gives an objective that is a sum of terms, some of them products $x_{ij} x_{ik}$ with $1 \le i \le m$ and $1 \le j \le k \le n$.

**Theorem.** Each product $x_{ij} x_{ik}$ in the expanded objective is replaced by a binary $y_{ijk}$ with $y_{ijk} \le x_{ij}$, $y_{ijk} \le x_{ik}$, $x_{ij} + x_{ik} - 1 \le y_{ijk}$, which makes the program an equivalent 0–1 integer linear program.

## Expansion

For binary variables the three linear constraints force $y_{ijk} = x_{ij} x_{ik}$, so the objective value is unchanged at every feasible point.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen, X. Huang, "BinPacker: packing-based de novo transcriptome assembly from RNA-seq data", PLoS Computational Biology 12 (2016) e1004772, Methods, Section 3, Step 4, and Theorem 3 in S1 Text, <https://doi.org/10.1371/journal.pcbi.1004772> (PMC4760927).
