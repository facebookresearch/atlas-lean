# Scalar clocks are incomplete and vector clocks need n dimensions

An execution of $n$ processes is a finite list of events, each of a process, and [happened-before](../../lamport-clocks/happens-before.md) is a relation on its positions. A timestamp assignment *characterizes* happened-before on an execution if, for all positions $a$ and $b$, $a$ happened before $b$ if and only if the timestamp of $a$ is smaller than that of $b$. Timestamps in $\alpha^d$, for a linear order $\alpha$, are compared in the strict product order: smaller means at most in every coordinate and different.

For every $n \ge 2$ there is a [well-formed](../../lamport-clocks/well-formed.md) finite execution of $n$ processes in which each send is received at most once ([single delivery](../single-delivery.md)), such that

1. its [vector timestamps](../../vector-clocks/timestamps.md), with one natural-number coordinate per process, characterize happened-before on it, and
2. every assignment of timestamps in $\alpha^d$ that characterizes happened-before on it, for any $d \in \mathbb{N}$ and any linear order $\alpha$, has $d \ge n$.

For $d = 1$, clause 2 says that no scalar timestamps in a linear order characterize happened-before on this execution, even when concurrent events may receive equal timestamps.

## Remarks

The source's claims beyond the statement above. Lamport's scalar timestamps increase strictly along happened-before ([the clock condition](../../lamport-clocks/clock-condition.md)), and breaking their ties by process yields a total order that extends happened-before ([Lamport's total order extends happened-before](../../lamport-clocks/total-before-of-happens-before.md), [Lamport's order is total](../../lamport-clocks/total-before-total.md)). The vector timestamps of Mattern and Fidge characterize happened-before in every execution ([vector clocks characterize happened-before](../../vector-clocks/happens-before-iff-lt.md)). The witness execution is the [crown](../crown.md).

## Sources

- Bernadette Charron-Bost, "Concerning the Size of Logical Clocks in Distributed Systems", Information Processing Letters, 1991.
- Leslie Lamport, "Time, Clocks, and the Ordering of Events in a Distributed System", Communications of the ACM, 1978.
- Friedemann Mattern, "Virtual Time and Global States of Distributed Systems", Parallel and Distributed Algorithms, North-Holland, 1989.
- Colin J. Fidge, "Timestamps in Message-Passing Systems That Preserve the Partial Ordering", Proceedings of the 11th Australian Computer Science Conference, 1988.
