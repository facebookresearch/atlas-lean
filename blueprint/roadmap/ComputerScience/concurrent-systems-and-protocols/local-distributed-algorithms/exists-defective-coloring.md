# Defective Colouring

Every finite simple graph of maximum degree $\Delta$ has a $d$-defective colouring with
$k = \lceil(\Delta + 1) / (d + 1)\rceil$ available colours: each vertex has at most $d$ neighbours
of its own colour. Here $d \in \mathbb{N}$ expresses the nonnegative integer defect bound, and
natural-number division $(\Delta + d + 1) / (d + 1)$ equals this ceiling since $d + 1 > 0$.

The palette `Fin k` is a relabelling of $\{1, \dots, k\}$; every colour need not be used.
For $d = 0$, the neighbour bound is precisely proper colouring. Connectedness and distinct
polynomially bounded vertex identifiers describe the distributed setting and are unnecessary
for this existence result, which holds for every finite simple graph, including the empty graph.

## Sources

- L. Lovász, "On decomposition of graphs", Studia Scientiarum Mathematicarum Hungarica 1 (1966); F. Kuhn, "Weak Graph Colorings: Distributed Algorithms and Applications", SPAA 2009.
