# The bakery algorithm over safe registers as a CSLib labelled transition system

A transition has a source state, a label and a target state. It exists exactly when a local
bakery step from the source with that label produces a new local state for the process named by
the label, and the target replaces just that process's local state with the result.

## Sources

- introduced here, for the algorithm of L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*, Comm. ACM 17(8), 1974, 453–455, p. 454, which is stated there for $N$ asynchronous processors communicating only through shared memory.
