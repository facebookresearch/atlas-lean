# Register allocation

Assigning machine registers to the temporaries of a program. Graph-coloring allocation colors an interference graph built from [live-variables analysis](../../static-analysis/live-variables-analysis.md); deciding colorability with $k$ registers is NP-complete for general programs, so allocators simplify low-degree nodes and coalesce moves conservatively. For programs in strict SSA form the interference graph is chordal and the dominance order gives an optimal coloring, while after classical SSA elimination the problem is NP-complete again. Linear-scan allocation works on live intervals. That coloring preserves semantics is [stated separately](../compiler-correctness/register-allocation-by-graph-coloring-preserves.md).

- [Interference graphs](interference-graphs.md)
- [Register allocation is NP-complete](register-allocation-is-np-complete.md)
- [Every finite graph is the interference graph of a program](every-finite-graph-is-the-interference-graph-of-a-program.md)
- [A program whose interference graph is a graph plus a universal vertex](program-whose-interference-graph-is-a-graph-plus-a-universal-vertex.md)
- [Removing a low-degree node preserves colorability](removing-a-low-degree-node-preserves-colorability.md)
- [Briggs's conservative coalescing](briggs-s-conservative-coalescing.md)
- [Conservative coalescing after simplification](conservative-coalescing-after-simplification.md)
- [George's coalescing criterion](george-s-coalescing-criterion.md)
- [Perfect elimination orders and chordal graphs](perfect-elimination-orders-and-chordal-graphs.md)
- [Greedy coloring along a perfect elimination order](greedy-coloring-along-a-perfect-elimination-or.md)
- [Interference in strict SSA programs](interference-in-strict-ssa-programs.md)
- [Interfering SSA variables have comparable definitions](interfering-ssa-variables-have-comparable-defi.md)
- [The earlier of two interfering SSA variables is live at the later definition](the-earlier-of-two-interfering-ssa-variables.md)
- [A non-adjacent pair orders SSA definitions](a-non-adjacent-pair-orders-ssa-definitions.md)
- [Interfering variables of a strict SSA program are simultaneously live](cliques-in-ssa-interference-graphs.md)
- [Dominance order gives a perfect elimination order](dominance-order-gives-a-perfect-elimination-order.md)
- [Optimal coloring of SSA interference graphs](optimal-coloring-of-ssa-interference-graphs.md)
- [Register allocation after classical SSA elimination is NP-complete](register-allocation-after-classical-ssa-eliminati.md)
- [The spill everywhere problem](the-spill-everywhere-problem.md)
- [Spill everywhere on interval graphs is polynomial](spill-everywhere-on-interval-graphs-is-polynom.md)
- [Spill everywhere is NP-complete on chordal graphs](spill-everywhere-is-np-complete-on-chordal-gra.md)
- [Maximum-weight subtree selection with bounded overlap](maximum-weight-subtrees-with-bounded-overlap.md)
- [Spill everywhere with few registers on chordal graphs](spill-everywhere-with-few-registers-on-chordal.md)
- [Linear-scan register allocation](linear-scan-register-allocation.md)
- [Criterion by positions for a perfect elimination order](is-perfect-elimination-order-iff.md)
- [Chordality via a finite listing](is-chordal-iff-exists-perfect-eliminatio.md)
- [Subtree intersection graph](subtree-intersection-graph.md) — represents each indexed subtree by a vertex.
- [Clique number equals maximum subtree load](clique-number-equals-maximum-subtree-load.md) — turns a graph clique bound into a bound at each point of the tree.
- [Chordal graphs are subtree intersection graphs](chordal-graphs-are-subtree-intersection-graphs.md) — states Gavril's characterization in both directions.
- [A padded star encodes exact cover by triples](a-padded-star-encodes-exact-cover-by-triples.md) — isolates the reduction to lowering the clique number by one.
