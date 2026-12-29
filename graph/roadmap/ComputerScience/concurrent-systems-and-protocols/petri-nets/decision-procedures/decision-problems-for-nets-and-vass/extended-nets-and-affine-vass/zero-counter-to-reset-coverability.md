# Two-counter reachability with zero counters reduces to reset-net coverability with one inhibitor arc

Given a two-counter machine and a designated control location $l_f$, one can effectively construct an initialized reset net with exactly one inhibitor arc and a designated place $q$ such that some reachable marking has at least one token at $q$ if and only if the machine can reach $l_f$ with both counters zero.

The machine has finitely many control locations, a specified initial location, and two nonnegative integer counters initially zero. A location has at most one instruction: increment a counter and jump, decrement a positive counter and jump, or choose between two specified destinations according to whether a counter is zero or positive. The net is a finite place/transition Petri net with a specified initial marking. Each transition may empty a specified set of places after consuming its ordinary inputs and before producing its outputs. The single inhibitor arc specifies one transition and one place, and requires that place to be empty before that transition can fire. Reachability on either side allows a finite run of length zero.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Two-counter machines are universal](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof depends on

- [The token-count invariant in the reset-net simulation of two counters](reset-simulation-counter-invariant.md)

## Sources

- Pierre Ganty and Rupak Majumdar, "Algorithmic verification of asynchronous programs", ACM Transactions on Programming Languages and Systems 34(1), Article 6 (2012), doi:10.1145/2160910.2160915; arXiv:1011.0551v3, Section 7.6, proof of Theorem 7.14, pp. A:38–A:39.
