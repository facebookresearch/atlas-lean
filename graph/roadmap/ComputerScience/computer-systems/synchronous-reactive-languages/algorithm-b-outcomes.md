# Algorithm B and the join of outcomes

Fix a complete network with binary input held fixed and a binary start
$q$. Let $O(q)$ consist of the states reached by following a path from
$q$ to a non-transient multiple-winner cycle and then a path from that
cycle. Either path may have length zero. Exits from the cycle count.

Order ternary vectors coordinatewise with unknown above the two
incomparable bits. Run A from $q$ by joining each vector with its
separately extended excitation. From the stationary vector $A(q)$ run
B by iterating that excitation alone. Then $O(q)$ is nonempty and

$$
B(A(q))=\bigvee_{y\in O(q)}y.
$$

This includes the empty network, with the single empty state as outcome.
The join reports agreement one coordinate at a time.

## Expansion

Verify the upper bound through every B iteration on a non-transient
cycle and on its exits. For the reverse bound, check that each unknown
can take both bits on a reachable non-transient cycle, including wires
whose receiving gate has a determined output.

## Depends on

- [Complete network of a Boolean equation system](complete-network-of-a-boolean-equation-system.md)
- [Multiple-winner outcomes after non-transient cycles](multiple-winner-outcomes.md)
- [Termination of ternary Algorithms A and B](ternary-simulation-termination.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [Algorithm A and the join of reachable states](algorithm-a-reachable-states.md)
- [First changes in a complete network](first-changes-in-a-complete-network.md)

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §2.3.3, Figure 2.17 and Theorems 2.17 and 2.19 (not read; unverified).
