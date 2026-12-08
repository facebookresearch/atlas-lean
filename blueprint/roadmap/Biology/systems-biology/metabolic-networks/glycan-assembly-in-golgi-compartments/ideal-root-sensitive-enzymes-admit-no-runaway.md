# Ideal root-sensitive enzymes admit no runaway

This page asks whether oligomer growth in one Golgi-like compartment can go on forever and produce unbounded tandem repeats when every enzyme of the compartment recognizes its acceptor monomer by the full chain that links it to the root.

**Model.** An oligomer is a rooted tree of monomers of finitely many types. A compartment contains a finite set of enzymes, and each enzyme adds one donor monomer at a specific position of a matching acceptor-substrate. With monomers in excess and oligomers growing independently, growth in a compartment is a continuous-time Markov chain. Its states are oligomers, and its transitions are single-monomer additions, with rates proportional to enzyme concentrations. The reachable states from an input oligomer form an acyclic **reaction network**.

The *chain to the root* (root chain) of a monomer is the path of monomers from it to the root monomer of the oligomer, and its length is the *depth* of the monomer. An enzyme is *root-sensitive* when its acceptor-substrate is a monomer type with a specific chain to the root. A root-sensitive enzyme is *ideal* when it reads this root chain to arbitrary depth, so that its acceptor monomer is at a fixed depth from the root.

A **runaway reaction** is an infinite path in the reaction network (unbounded tandem repeats).

**Lemma.** Ideal root-sensitive enzymes admit no runaway reactions.

## Expansion

Root-sensitive enzymes act at a fixed depth, so chains are bounded.

## Sources

- A. Jaiman, M. Thattai, "Golgi compartments enable controlled biomolecular assembly using promiscuous enzymes", eLife 9 (2020) e49573, Appendix 2, closing remark of the proof of Lemma 1, <https://doi.org/10.7554/eLife.49573>, PMCID PMC7360365.
