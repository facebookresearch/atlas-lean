# Dolev–Reischuk–Strong round lower bounds for simultaneous and eventual Byzantine agreement

With at most t faulty processors among n, t < n − 1, every simultaneous Byzantine agreement algorithm runs at least t + 1 rounds even in a failure-free execution, and every eventual Byzantine agreement algorithm runs at least min(t + 1, f + 2) rounds in some execution with at most f faults.

**Theorem (Dolev, Reischuk and Strong, 1990).** Consider $n$ processors that exchange messages in synchronous rounds over reliable point-to-point links, with no assumption on authentication for the lower bounds, at most $t$ of which may be faulty, with $1 \le t < n - 1$. A Byzantine agreement algorithm tolerates $t$ faults if in every execution with at most $t$ faulty processors all nonfaulty processors decide, they decide the same value, and if all nonfaulty processors start with the same value $v$ they decide $v$. The algorithm *runs* $r$ rounds in an execution if some nonfaulty processor decides in round $r$ and none decides later. In *simultaneous* Byzantine agreement (SBA) all nonfaulty processors must in addition decide in the same round; in *eventual* Byzantine agreement (EBA) they may decide in different rounds. Then:

1. every SBA algorithm that tolerates $t$ faults runs at least $t + 1$ rounds in some execution in which no processor is faulty (indeed in every failure-free execution, since its decision round in such runs cannot be earlier than $t + 1$);
2. for every $f$ with $0 \le f \le t$, every EBA algorithm that tolerates $t$ faults runs at least $\min(t + 1, f + 2)$ rounds in some execution in which at most $f$ processors are faulty.

The source also presents EBA algorithms that stop early, matching item 2 for a range of $t$ described in its abstract as $t$ of order $\sqrt n$; that upper bound is not part of this statement.

## Expansion

A formal proof of the SBA bound proceeds by indistinguishability: one builds a chain of executions, each differing from the next in the behaviour of one processor and indistinguishable through round $t$ to some nonfaulty processor, showing that a simultaneous decision before round $t + 1$ in a failure-free execution would also be taken in an execution with $t$ faults in which agreement or validity fails; simultaneity transfers the decision round from one processor to all. The EBA bound $\min(t + 1, f + 2)$ refines the Fischer–Lynch chain argument: the adversary spends at most $f$ faults, crashing one processor per round so that some nonfaulty processor remains unable to distinguish executions with different required decisions through round $f + 1$. These are lower bounds on the round in which the last nonfaulty processor decides, so an algorithm that delays its decisions further is not excluded.

Key unstated prerequisites needed before this node is ready for formalization:

- The synchronous round model with arbitrary processor faults, and the notion of an algorithm tolerating $t$ faults.
- Simultaneous versus eventual decision: formal definitions of SBA and EBA and of the number of rounds an execution runs.
- Chains of executions differing in one processor's behaviour, and indistinguishability for a nonfaulty processor through a given round.
- The Fischer–Lynch $t + 1$ round lower bound, of which items 1 and 2 are refinements.

## Depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Reaching Byzantine agreement](../solves.md)

## Proof depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Reaching Byzantine agreement](../solves.md)
- [Fischer–Lynch t + 1 round lower bound](fischer-lynch-t-1-round-lower-bound.md)

## Sources

- Danny Dolev, Ruediger Reischuk and H. Raymond Strong, "Early stopping in Byzantine agreement", *Journal of the ACM* 37(4), 1990, 720–741, [https://doi.org/10.1145/96559.96565](https://doi.org/10.1145/96559.96565) (the SBA and EBA lower bounds; the early-stopping algorithms are mentioned only as described in the abstract).
