# Conjecture holds

Claimed to hold (unrefereed): The paper's theorem and the external Lean challenge statement cover this target
clause by clause. Loopless is an extra hypothesis here; endpoint-count degree equals half-edge
degree when there are no loops; vertex-connectivity on the support of a 2-regular edge set is
equivalent to edge-chain connectivity; exactly-once list coverage gives a pairwise-disjoint
Finset cover; consecutive-in-tour pairs (wraparound included) match. The proof is
machine-checked per the repository's CI/Comparator, though not rebuilt in this audit. Single
target, is claimed to hold. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: N. Ulyanov, Graph Puzzles III.1: A Proof of Sabidussi's
Compatibility Conjecture, arXiv:2607.13225v2, https://arxiv.org/abs/2607.13225;
gexahedron/graph-puzzles-lean, SabidussiChallenge.lean, theorem sabidussi_compatibility_ordinary
(commit 82fec6e),
https://github.com/gexahedron/graph-puzzles-lean/blob/82fec6e1cab396ec4a4a1b13aed75f0384920d8f/SabidussiChallenge.lean;
Open Problem Garden, Sabidussi compatibility,
https://www.openproblemgarden.org/op/decomposing_an_eulerian_graph_into_cycles_with_no_two_consecutives_edges_on_a_prescirbed_eulerian_tour.
Moved from `OpenConjectures/GraphTheory/SabidussiEulerianDecomposition`.
