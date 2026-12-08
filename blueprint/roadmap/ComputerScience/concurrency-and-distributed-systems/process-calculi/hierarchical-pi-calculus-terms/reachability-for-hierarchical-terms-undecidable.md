# Reachability for hierarchical pi-calculus terms is undecidable

Reachability of a given term remains undecidable for hierarchical π-calculus terms, even for those certified by the hierarchical type system, although their coverability problem is decidable.

**Theorem.** The reachability problem (given $P$ and $Q$, is a term structurally congruent to $Q$ reachable from $P$?) is undecidable for [hierarchical terms](hierarchical-pi-calculus-terms.md) $P$. The proof (Theorem 8 of the source) reduces reachability of Minsky machine configurations to reachability of typably hierarchical terms, through a weak encoding: some runs of the encoding are spurious, but reaching the encoding of a target configuration is possible only along runs that simulate the machine.

## Depends on

- [Hierarchical terms of the pi-calculus](hierarchical-pi-calculus-terms.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

The reduction is from reachability of Minsky (two-counter) machines, through a *weak* encoding: not every run of the encoded term represents a real run of the machine. Reachability of an exact target term, unlike coverability, distinguishes the reachable terms that encode reachable configurations from the others, so the machine reaches its target configuration iff the encoding reaches the corresponding term. The encoding is typably hierarchical: it is typable in the source's type system for hierarchical terms (Section 4), so reachability stays undecidable for typably hierarchical terms. A good expansion states that type system on a page of its own and links it here, together with a page for the undecidability of reachability for Minsky machines in the form the reduction uses.

The result separates the fragment from models such as Petri nets, whose reachability is decidable, and from $\mathrm{CCS}^!$, which is contained in it and has decidable reachability. Coverability (reaching a term into which a given query embeds) is decidable for depth-bounded and hence for hierarchical terms, which suffices for many safety properties.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, "On Hierarchical Communication Topologies in the π-calculus", in *Programming Languages and Systems (ESOP 2016)*, Lecture Notes in Computer Science 9632, Springer, 2016, pp. 149–175, <https://doi.org/10.1007/978-3-662-49498-1_7>; read as arXiv:1601.01725v2, <https://arxiv.org/abs/1601.01725v2>: Theorem 8 in Section 7.1 ("Expressivity") and the encoding of Minsky machines in the appendix, in the numbering of that version.
