# Unambiguity and O(n^6) partition function of G_0

This page concerns the decomposition grammar for $0$-structures over two backbones. It asks whether the grammar supports the thermodynamic computations of RNA-RNA interaction prediction, and at what cost in time and space.

**Definitions.** A diagram over two backbones is a set of arcs on two oriented backbones, the RNA strands $R$ (first) and $S$, such that each vertex lies in at most one arc. Arcs may join two vertices of one strand, or one vertex of $R$ with one of $S$ (interaction arcs). A **$0$-structure** over two backbones is such a diagram in which every irreducible shadow formed by its arcs has genus $0$.

$\mathscr{G}_0$ is the decomposition grammar of $0$-structures over two backbones, given in [A grammar decomposing two-backbone 0-structures](a-grammar-decomposing-two-backbone-0-structures.md). It is built from secondary structures, gap structures, hybrids, tight structures and pre-tight structures. A grammar is **unambiguous** if each diagram it generates has exactly one derivation.

Fix sequences $R$ and $S$ and an energy $G(s)$ of each structure $s$. Let $R$ also denote the gas constant and $T$ the temperature. The **partition function** is $Q = \sum_{s} e^{-G(s)/RT}$. The sum runs over the $0$-structures over two backbones whose base pairs are all among $AU, UA, GC, CG, GU, UG$. A **Boltzmann sample** draws $s$ with probability $e^{-G(s)/RT}/Q$. A **hybrid block** is a maximal unbranched stem-loop of interaction arcs. A **gap structure** is a maximal region with base pairs over one backbone around a gap. Here $n$ is the sequence length.

**Theorem.** $\mathscr{G}_0$ is unambiguous, so it computes the partition function, base-pairing probabilities, probabilities of hybrid blocks and gap structures, and Boltzmann samples of $0$-structures over two backbones, with $O(n^6)$ time and $O(n^4)$ space for the partition function.

## Expansion

The most expensive production has six free indices over the two strands.

## Sources

- Jørgen E. Andersen, Fenix W.D. Huang, Robert C. Penner, Christian M. Reidys, "Topology of RNA-RNA Interaction Structures", Journal of Computational Biology 19 (2012), 928–943, <https://doi.org/10.1089/cmb.2011.0308>. Published version of arXiv:1112.6194, cited next; locators there refer to the arXiv version.
- Jørgen E. Andersen, Fenix W. D. Huang, Robert C. Penner, Christian M. Reidys, "Topology of RNA-RNA interaction structures", arXiv (2011). Theorem 2. <https://doi.org/10.48550/arXiv.1112.6194>
