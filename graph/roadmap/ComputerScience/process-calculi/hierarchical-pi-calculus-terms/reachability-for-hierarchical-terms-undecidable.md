# Reachability for hierarchical pi-calculus terms is undecidable

Reachability of a given term remains undecidable for hierarchical π-calculus terms, even for those certified by the hierarchical type system, although their coverability problem is decidable.

**Theorem.** The reachability problem (given $P$ and $Q$, is a term structurally congruent to $Q$ reachable from $P$?) is undecidable for [hierarchical terms](hierarchical-pi-calculus-terms.md) $P$. The proof (Theorem 8 of the source) reduces reachability of Minsky machine configurations to reachability of typably hierarchical terms, through a weak encoding: some runs of the encoding are spurious, but reaching the encoding of a target configuration is possible only along runs that simulate the machine.

## Depends on

- [Hierarchical terms of the pi-calculus](hierarchical-pi-calculus-terms.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [π-calculus processes for Minsky instructions](../calculus/minsky-instruction-processes.md)
- [A reset leaves the old counter tokens behind](../calculus/minsky-counter-reset-residue.md)

## Expansion

State the undecidability of two-counter Minsky configuration reachability for the instruction and input conventions used in the reduction. Define the full encoding of a machine configuration, including its instruction processes, counter servers, pointers, and current instruction signal. Prove that each genuine machine run reaches the corresponding clean encoding and, conversely, that reaching a term structurally congruent to a clean target encoding implies that the machine reaches the target configuration. For the converse, a decrement command issued at zero must be shown to stall the simulation, and a reset command issued at a positive counter value must be shown to prevent any subsequent match with a clean target because of the private residue.

State the hierarchical type system of Section 4 and verify that the initial encoding has a typing derivation in a safe environment and is shaped by the same finite hierarchy, so that the soundness result applies. This establishes undecidability even with the initial process restricted to typably hierarchical terms.

For comparison, ordinary Petri nets have decidable reachability, and $\mathrm{CCS}^!$ (CCS with replication) embeds in the typably hierarchical fragment while retaining decidable reachability. Coverability asks whether a reachable term embeds a given query, rather than whether it matches the query up to structural congruence. Decidability of coverability for depth-bounded terms yields decidability for hierarchical terms because every hierarchical term is depth-bounded. In particular, coverability decides safety properties that prohibit a specified pattern from embedding in any reachable term.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, "On Hierarchical Communication Topologies in the π-calculus", in *Programming Languages and Systems (ESOP 2016)*, Lecture Notes in Computer Science 9632, Springer, 2016, pp. 149–175, <https://doi.org/10.1007/978-3-662-49498-1_7>; read as arXiv:1601.01725v2, <https://arxiv.org/abs/1601.01725v2>: Theorem 8 in Section 7.1 ("Expressivity") and the encoding of Minsky machines in the appendix, in the numbering of that version.
