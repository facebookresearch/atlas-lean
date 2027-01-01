# BinPacker: cuts and coverage assignments

BinPacker compares junction read counts with the depths of transcript fragments in a finite
[splicing graph](../splicing-graph.md). The graph has a source $s$ and a sink $t$; each
vertex lies on an $s$–$t$ path.

- **Cuts.** A gap between consecutive vertices in a
  [topological order](../../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-topological-order.md)
  singles out the edges crossing it. The [cut-set theorem](../gap-arcs-maximal.md) describes
  their maximal incompatibility. Here [compatibility](../../../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/arcs-compatible.md)
  means that one directed path contains both edges.
- **Packing.** At an internal vertex let $m$ count the incoming edges and $n$ the fragments
  on the outgoing edges. For $n \ge m$, the incoming read counts are bin capacities and the
  fragment depths are item sizes. The [assignment constraints](../is-packing-assignment.md)
  with lower bound one [use every bin and place each item once](../is-packing-assignment-one-iff.md).
  The [0–1 quadratic program](../is-optimal-packing.md) minimizes the
  [sum of squared mismatches](../packing-objective.md), allowing both overfilling and underfilling.
- **Linearization.** In the [0–1 linear program](../is-optimal-linearized.md), the
  [linear objective](../linear-objective.md) uses one
  [binary product variable](../is-linearized-assignment.md) per bin and pair of item indices
  $j \le k$, including the diagonal. See [which products the constraints enforce](../eq-mul.md),
  [feasibility of the product extension](../is-linearized-assignment-mul.md),
  [equality of objective values at feasible points](../linear-objective-eq.md) and
  [the correspondence between optimal solutions](../is-optimal-linearized-iff.md).

## Remarks

The source's claims beyond the statement above.

Liu et al. describe the following features of the full sweep (Methods, Section 3, Steps 1–4,
Equations (1) and (2) (not read; unverified)). To represent internal starts and ends, they add
an edge from $s$ when the outgoing weight exceeds the incoming weight by a user-set ratio,
and an edge to $t$ for the opposite imbalance. At a trap vertex ($m > n$) they exchange the
roles of bins and items, with [lower bounds given by previous item counts](../is-packing-assignment.md).
They report that each assignment extends a fragment by one vertex and that the sweep across
successive cuts, reversing direction at trap vertices, yields $s$–$t$ paths covering every edge.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen, X. Huang, "BinPacker: packing-based de novo transcriptome assembly from RNA-seq data", PLoS Computational Biology 12 (2016) e1004772, Methods, Sections 2 ("Topological ordering of splicing graph and detecting a maximal set of pairwise incompatible edges") and 3 (Steps 1–4, Equations (1) and (2)), <https://doi.org/10.1371/journal.pcbi.1004772> (PMC4760927).
