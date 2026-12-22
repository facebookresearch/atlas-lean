# Multitype hierarchical stem–progenitor lineage branching model

A hierarchical $(K + 1)$-compartment cell lineage models stem cells, intermediate transit-amplifying progenitor stages, and terminally differentiated post-mitotic cells as a feed-forward multitype Galton–Watson branching process with bidiagonal upper-triangular mean offspring matrix $M$.

**Definition.** Fix stage count $K \ge 1$ indexing compartment $0$ (stem cells), compartments $1, \dots, K - 1$ (transit-amplifying progenitors), and compartment $K$ (terminally differentiated cells). Let $Z_n = (Z_{n,0}, Z_{n,1}, \dots, Z_{n,K}) \in \mathbb{N}^{K+1}$ be a discrete-time multitype Galton–Watson process with independent offspring vectors per cell and finite $(K + 1) \times (K + 1)$ mean offspring matrix $M = (m_{ij})_{0 \le i, j \le K}$ ($m_{ij} \ge 0$).

The lineage is a **feed-forward hierarchical stem–progenitor model** when $M$ is upper bidiagonal:

$$m_{ij} = 0 \quad \text{for all } j \notin \{i, i + 1\}, \qquad m_{K,K} = 0,$$

with self-renewal expectations $m_{ii} \ge 0$ ($0 \le i \le K - 1$) and forward differentiation expectations $m_{i, i+1} > 0$ ($0 \le i \le K - 1$). In particular, a compartment-$i$ cell dividing with probability $p_i \in [0, 1]$ into two compartment-$i$ daughters (self-renewal) and $1 - p_i$ into two compartment-$(i+1)$ daughters has $m_{ii} = 2 p_i$ and $m_{i, i+1} = 2(1 - p_i)$.

## Depends on

- [Mean identity for multitype Galton–Watson processes](../../../../../Probability/branching-processes/galton-watson-process/multitype-galton-watson-processes.md)
- [Symmetric and asymmetric stem-cell division branching model](stochastic-stem-cell-symmetric-asymmetric-division-model.md)

## Proof depends on

None.

## Sources

- M. Kimmel and D. E. Axelrod, *Branching Processes in Biology*, 2nd ed., Springer (2015), Ch. 4 (multitype branching processes in cell kinetics). <https://doi.org/10.1007/978-1-4939-1559-0>
- A. D. Lander, K. K. Gokoffski, F. Y. M. Wan, Q. Nie, and A. L. Calof, "Cell Lineages and the Logic of Proliferative Control", *PLoS Biology* 7(1) (2009), e1000015. <https://doi.org/10.1371/journal.pbio.1000015>
