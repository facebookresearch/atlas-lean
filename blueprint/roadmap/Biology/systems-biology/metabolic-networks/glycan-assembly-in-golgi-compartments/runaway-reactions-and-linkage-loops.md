# Runaway reactions and linkage loops

This page asks when oligomer growth inside one Golgi-like compartment of context-free or branch-sensitive enzymes can go on forever and produce unbounded tandem repeats. It also asks how the answer can be read from the linkages between monomer types that the enzymes of the compartment can make.

**Model.** An oligomer is a rooted tree of monomers of finitely many types. A compartment contains a finite set of enzymes, and each enzyme adds one donor monomer at a specific position of a matching acceptor-substrate. With monomers in excess and oligomers growing independently, growth in a compartment is a continuous-time Markov chain. Its states are oligomers, and its transitions are single-monomer additions, with rates proportional to enzyme concentrations. The reachable states from an input oligomer form an acyclic **reaction network**.

A *branch* of a monomer is the full sub-oligomer linked at a given carbon of that monomer. An *empty acceptor monomer* is an acceptor monomer with nothing linked to any carbon, except the carbon on its chain to the root of the oligomer.

Enzyme specificity is *context-free* when the acceptor-substrate is a monomer type. It is *branch-sensitive* when the acceptor-substrate is a monomer type having or lacking specific branches.

For context-free and branch-sensitive enzymes, the **linkage network** of a compartment is a directed graph. Its nodes are monomer types, plus *triggers*, which are branched acceptor-substrates that cannot be synthesized inside the compartment. It has an arrow from acceptor type to donor type whenever some enzyme of the compartment performs that linkage on an oligomer that can be synthesized in the compartment from an empty acceptor monomer. For each enzyme whose acceptor-substrate is a trigger, it also has an arrow from that trigger (a node with no incoming arrows) to the donor type of the enzyme.

A **runaway reaction** is an infinite path in the reaction network (unbounded tandem repeats).

**Lemma.** Let the enzymes of the compartment be context-free or branch-sensitive. A compartment has a runaway reaction if and only if its linkage network contains a directed cycle (a linkage loop).

## Expansion

Forward direction: an infinite path adds monomers forever, so some root-to-tip chain grows without bound. Because there are finitely many monomer types, two added monomers on that chain have the same type, and this is a cycle in the linkage network. Conversely, a cycle lets a branch containing another copy of the starting monomer type be grown on that type. The step can be iterated indefinitely, in the manner of the pumping lemma for regular languages.

## Sources

- A. Jaiman, M. Thattai, "Golgi compartments enable controlled biomolecular assembly using promiscuous enzymes", eLife 9 (2020) e49573, Appendix 2, Lemma 1, <https://doi.org/10.7554/eLife.49573>, PMCID PMC7360365.
