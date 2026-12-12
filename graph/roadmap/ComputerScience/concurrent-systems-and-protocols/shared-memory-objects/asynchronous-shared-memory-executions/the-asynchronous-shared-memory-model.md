# The asynchronous shared-memory model

In an asynchronous shared-memory system, $n$ processes communicate through shared base objects,
such as atomic registers or read-modify-write objects. A running process is a state machine:
its local state determines both its next operation on a particular object and how it will
update its state on receiving the operation's reply. Each object has its own state and atomic
operations, each of which takes the state of that object and returns a reply and a new state.
The initial state of every process and object is specified. A local state with no next
operation is a halting state.

## Remarks

A process is [classified as halted](local-status.md)
as soon as it enters a halting state, including at initialization, without another scheduled
event and without discarding its final local state. A
[configuration](configuration.md) collects the
process and object states. A schedule picks one event at a time; the
[transition rule](step.md) changes only the
participating process and, for an atomic operation, its selected object. There are
[finite](finite-execution.md) and
[infinite](infinite-execution.md) executions.
A [fair finite execution](fair-finite-executions.md)
ends with every process halted or crashed. In a
[fair infinite execution](fair.md), each process
that never stops performs atomic operations at arbitrarily late positions.

## Sources

- J. Aspnes, [*Notes on Theory of Distributed Systems*](https://arxiv.org/abs/2001.04235v6), arXiv:2001.04235v6 (2026), Chapter 16, §16.1 (Atomic registers) and §16.3 (Fairness and crashes)
- M. Herlihy, "Wait-free synchronization", *ACM Transactions on Programming Languages and Systems* 13(1):124–149, 1991
