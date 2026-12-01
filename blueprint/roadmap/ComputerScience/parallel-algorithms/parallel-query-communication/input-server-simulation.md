# Simulating the first round with relation input servers

Consider a connected, full, self-join-free conjunctive query on $k>0$ relations and the matching inputs of Beame, Koutris and Suciu's one-round lower bound. Fix a representation and restrict to parameter values for which the relation-by-relation placement of §2.4 is legal and even on every matching input under consideration. In this regime, a one-round lower bound with separate relation input servers also applies to a standard distributed-input algorithm: that algorithm must work on **every** legal initial placement, including this one. With $p$ workers and space exponent $\varepsilon$, the source bounds the total number of bits received by any one worker in each round, summed over its incoming messages, by $O(N/p^{1-\varepsilon})$, where $N$ is the size of the whole encoded input in bits.

Section 2.4 assigns the first $p/k$ workers pieces of the first relation, the next $p/k$ pieces of the second, and so on. These $k$ groups of exactly $p/k$ workers require $k\mid p$ **and** a split of each relation into pieces that meets the initial balance condition across all $p$ workers. Matching relations have equal tuple counts, but need not have equal encoded bit lengths. No rounding or alternative group-size rule is asserted here. These qualifications concern this literal grouping argument, not the scope of the published lower-bound theorem as a whole. The server holding a relation can simulate the first local computations of the workers in its group from that relation. The input servers send to the workers in the first round and take no further part.

**Scope.** This comparison is not a simulation theorem for two instances of the [raw-position reporting predicate](raw-position-communication.md). It does not specify how to frame packets that reconstruct complete worker views within an exact integer cap. In that distinct convention, the [zero-cap result](separate-zero-cap.md) says that on a completed separate-input run at cap zero, workers have empty initial words and receive only empty messages.

## Depends on

- [Matching databases](../../databases/join-processing/matching-databases.md) — the inputs of the one-round lower bound.

## Sources

- Paul Beame, Paraschos Koutris and Dan Suciu, *Communication Steps for Parallel Query Processing*, PODS 2013, §2.1 (asymptotic receive bound), §2.4 (relation input servers and the grouped-placement simulation), §§2.5 and 3.2 (matching inputs and the one-round lower bound). [Authors' copy](https://homes.cs.washington.edu/~beame/papers/mpcpods.pdf).
