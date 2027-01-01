# Computational power of stochastic CRNs: universal with error, limited without

This node collects the computational power of stochastic chemical reaction networks, after Soloveichik, Cook,
Winfree and Bruck.

## Proof depends on

- [Reachability in Petri nets is decidable](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/reachability-is-decidable.md): it decides whether one state of a chemical reaction network can be reached from another
- [Confluent stochastic CRNs have decidable acceptance and rejection](confluent-stochastic-crns-decidable-acceptance-and-rejection.md)

## Expansion


A sound expansion has separate pages for:

1. **Bounded-error universality.** Under well-mixed stochastic kinetics, a chemical reaction network with finitely many
   species simulates a register machine, and hence a Turing machine, with error probability bounded by any prescribed
   $\varepsilon > 0$ for the whole computation, with the time overhead and output/halting convention of the source.
2. **Zero-error limitation.** Computation that is correct with probability one is not Turing universal: the questions it
   depends on are reachability questions for vector addition systems (Petri nets), which are decidable.
3. **Probabilities.** Questions about the probability of behaviours of stochastic networks are undecidable, a
   different question from reachability.

A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Statement prerequisite: Turing machine.

For exact-state reachability, read the network as a [Petri net](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/place-transition-petri-nets.md): species are the places, reactions the transitions, reactant and product multiplicities the arc weights, and molecule counts the marking. The linked theorem then decides whether a finite sequence of enabled reactions takes one state to another, whatever the propensities; a network without species and reactions is trivial. Species producibility, which fixes only the presence of one species, is a different question. The zero-error pages use it to decide acceptance and rejection under the confluent output convention with computable input encodings. The Turing-machine definition, bounded-error simulation, and undecidability of probability questions remain outside this expansion.

## Depends on

- [CRNs as computing devices](crns-as-computing-devices.md)

## Sources

- Programmability of Chemical Reaction Networks — M. Cook, D. Soloveichik, E. Winfree, J. Bruck, Sec. 1 (zero-error limitation and decidable reachability), Theorem 3 (undecidable probabilities), Definition 5 and Theorem 4 (register machines with error at most ε), Theorem 6 (Turing machines with polynomial slowdown). <https://users.cs.duke.edu/~reif/courses/molcomplectures/DNA.HybridizationReactions/ComplexityChemicalReactionNetworks/ComplexityChemicalReactionNetworksBruck.pdf>
