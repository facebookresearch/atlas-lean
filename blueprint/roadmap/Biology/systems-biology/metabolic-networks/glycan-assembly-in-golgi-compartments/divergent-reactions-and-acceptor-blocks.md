# Divergent reactions and acceptor blocks

This page asks when oligomer growth in one Golgi-like compartment of enzymes can split into mutually exclusive fates. It relates such splits to pairs of enzymes in which the action of one prevents the later action of the other, and it compares the three classes of enzyme specificity.

**Model.** An oligomer is a rooted tree of monomers of finitely many types. A compartment contains a finite set of enzymes, and each enzyme adds one donor monomer at a specific position of a matching acceptor-substrate. With monomers in excess and oligomers growing independently, growth in a compartment is a continuous-time Markov chain. Its states are oligomers, and its transitions are single-monomer additions, with rates proportional to enzyme concentrations. The reachable states from an input oligomer form an acyclic **reaction network**. A *fork* is a state with two or more outgoing reactions. Two paths *reconverge* when they reach a common oligomer.

A *branch* of a monomer is the full sub-oligomer linked at a given carbon of that monomer. The *chain to the root* of a monomer is the path of monomers from it to the root monomer of the oligomer. Enzyme specificity is classified in three ways. It is *context-free* when the acceptor-substrate is a monomer type. It is *branch-sensitive* when the acceptor-substrate is a monomer type having or lacking specific branches. It is *root-sensitive* when the acceptor-substrate is a monomer type with a specific chain to the root.

Two enzymes form an **acceptor block** if the action of one prevents the later action of the other. The block is bidirectional when they compete for the same acceptor-substrate. For branch-sensitive enzymes, it can also be unidirectional, when the acceptor-substrate of one lies on a branch of the acceptor-substrate of the other.

A **divergent reaction** is a fork in the reaction network beyond which paths never reconverge.

**Lemma.** A divergent reaction implies an acceptor block. For root-sensitive and context-free enzymes the converse holds as well (only bidirectional blocks are possible); for branch-sensitive enzymes an acceptor block need not produce divergence.

## Expansion

At a fork, two enzymes can act on the same oligomer. If each could still act after the other, the two orders would reconverge, so the action of one enzyme disables the other. For context-free and root-sensitive specificities, this can only happen by competing for the same acceptor site, and after that no path can undo the choice. For branch-sensitive enzymes, a later enzyme can restore a common descendant.

## Sources

- A. Jaiman, M. Thattai, "Golgi compartments enable controlled biomolecular assembly using promiscuous enzymes", eLife 9 (2020) e49573, Appendix 2, Lemma 2, <https://doi.org/10.7554/eLife.49573>, PMCID PMC7360365.
