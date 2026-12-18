# Repeated coverability is undecidable for unrestricted broadcast protocols

**Theorem (Guillou, Sangnier and Sznajder, Theorem 2.3, attributed there to Esparza, Finkel and Mayr).** [Repeated coverability of a broadcast transition](repeated-coverability-of-a-broadcast-transition.md) is undecidable for unrestricted broadcast protocols. The question concerns a single process firing the designated broadcast infinitely often, not just visiting its source state.

## Depends on

- [Broadcast protocols and their networks](broadcast-protocols-and-their-networks.md)
- [Repeated coverability of a broadcast transition](repeated-coverability-of-a-broadcast-transition.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) (undecidability of halting with both counters initially zero)

## Remarks

The source's claims beyond the statement above. Guillou, Sangnier and Sznajder (§1, p. 53:2) contrast this liveness question with ordinary state coverability, which asks whether some process can reach a given state and is Ackermann-complete. For the Wait-Only restriction, see:

- [Repeated coverability for Wait-Only broadcast protocols is in EXPSPACE](wait-only-repeated-coverability-in-expspace.md)
- [Repeated coverability for Wait-Only broadcast protocols is PSPACE-hard](wait-only-repeated-coverability-pspace-hard.md)

## Expansion

The reduction from two-counter halting still needs three steps for this formulation of RepCover:

- Initialize the simulation from a finite population entirely in the protocol's initial state.
- Simulate the machine by broadcasts with mandatory reception, without rendezvous steps.
- Prove that the machine halts if and only if some such population has an infinite execution in which one fixed process takes the designated broadcast infinitely often. The existence of an arbitrary infinite execution is not the target condition.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, [*Wait-Only Broadcast Protocols Are Easier to Verify*](https://doi.org/10.4230/LIPIcs.MFCS.2025.53), MFCS 2025, LIPIcs 345, pp. 53:1–53:17, §1 (state coverability and liveness), §2 (RepCover and Theorem 2.3, including the attribution immediately after it), §5 (Theorems 5.2 and 5.4 for Wait-Only protocols).
- The same authors, [*Wait-Only Broadcast Protocols are Easier to Verify*](https://arxiv.org/abs/2506.22144v1), arXiv:2506.22144v1 (2025), §1, §2.2 (Repeated Coverability and Theorem 2.4 with its attribution), abstract and §5 (Wait-Only bounds). Appendix A, pp. 18–19, gives the two-counter halting problem and a broadcast simulation for synchronization, not a proof for RepCover.
- Javier Esparza, Alain Finkel and Richard Mayr, [*On the Verification of Broadcast Protocols*](https://doi.org/10.1109/LICS.1999.782630), LICS 1999, pp. 352–359, Theorem 5.1 as cited by Guillou, Sangnier and Sznajder (not read; unverified).
