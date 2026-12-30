# Algorithm A and the join of reachable states

Fix a complete network with binary input held fixed and a binary
initial state $q$. Let $R(q)$ consist of the states reachable from $q$
in finitely many multiple-winner steps, including $q$. Each step flips
a nonempty subset of the unstable coordinates or stays at a stable
state. Allow zero inputs or no equations.

In the coordinatewise order with unknown above the incomparable bits,
Algorithm A, iterating the join with the separately extended excitations
from $q$, satisfies

$$
A(q)=\bigvee_{y\in R(q)}y.
$$

Thus a coordinate is unknown in the result exactly when it takes both
bits among reachable states. For an empty network the join is over the
singleton containing the empty state.

## Expansion

Verify that the final ternary vector bounds every reachable state and
that each unknown coordinate can actually change. Check wires separately
from their drivers. The two bits for different coordinates may have
different witnessing paths.

## Depends on

- [Complete network of a Boolean equation system](complete-network-of-a-boolean-equation-system.md)
- [General multiple-winner transitions](general-multiple-winner-transitions.md)
- [Termination of ternary Algorithms A and B](ternary-simulation-termination.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [First changes in a complete network](first-changes-in-a-complete-network.md)

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §2.3.3, Figure 2.17 and Theorems 2.17 and 2.19 (not read; unverified).
