# The token-count invariant in the reset-net simulation of two counters

Let $L$ be the finite set of control locations of a two-counter machine, with initial location $l_0$ and designated location $l_f$ in $L$. Each location has at most one instruction: increment counter $j$ and go to a successor; decrement counter $j$ when it is positive and go to a successor; or branch to one successor if counter $j$ is zero and to another if it is positive. Here $j\in\{1,2\}$, all successors lie in $L$, and both counters start at zero.

Construct a net with a place for each location and four distinct fresh places $c_1,c_2,\mathit{cnt},q$. Initially only $l_0$ has a token, and it has exactly one. Each simulation transition consumes one token from its instruction location and produces one at its destination. In addition:

- An increment produces one token each at $c_j$ and $\mathit{cnt}$.
- A decrement consumes one token each from $c_j$ and $\mathit{cnt}$.
- A zero test has two transitions. The zero branch resets $c_j$; the positive branch consumes and returns one token at $c_j$.

The only other transition consumes one token from $l_f$ and produces one at $q$; it has the only inhibitor arc, which requires $\mathit{cnt}$ to be empty before firing. There are no unlisted inputs, outputs, or resets. A transition must have all its input tokens available; it removes them, empties each reset place, and then deposits its output tokens.

For every finite firing sequence from the initial marking to a marking $m$, one has $m(\mathit{cnt})\ge m(c_1)+m(c_2)$. Equality holds exactly when no reset in the sequence removes a token.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Two-counter machines are universal](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof depends on

None.

## Sources

- Pierre Ganty and Rupak Majumdar, "Algorithmic verification of asynchronous programs", ACM Transactions on Programming Languages and Systems 34(1), Article 6 (2012), doi:10.1145/2160910.2160915; arXiv:1011.0551v3, Section 7.6, proof of Theorem 7.14, pp. A:38–A:39.
