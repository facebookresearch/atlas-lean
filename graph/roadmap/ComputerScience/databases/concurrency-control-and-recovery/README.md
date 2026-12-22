# Concurrency control and recovery

Recoverability classes of transaction histories, timestamp ordering and multiversion concurrency control, multiversion histories and one-copy serializability, snapshot isolation and its dangerous structures, liveness of the wait-die and wound-wait schemes, and write-ahead logging with undo/redo recovery. Conflict serializability and two-phase locking have folders of their own.

- [Recoverable, cascadeless and strict schedules](recoverable-cascadeless-and-strict-schedules.md)
- [Basic timestamp ordering serializes committed transactions in timestamp order](basic-timestamp-ordering-serializes-in-timestamp-order.md)
- [Topological orders of an acyclic multiversion serialization graph give one-copy serial equivalents](acyclic-mvsg-topological-order-gives-one-copy-serial-history.md)
- [Multiversion timestamp ordering produces one-copy serializable histories](multiversion-timestamp-ordering-is-one-copy-serializable.md)
- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [One-copy serializability of finite histories is decidable](one-copy-serializability-of-finite-histories-is-decidable.md)
- [Snapshot isolation and the write-skew anomaly](snapshot-isolation-and-the-write-skew-anomaly.md)
- [Dangerous structures in non-serializable SI histories](dangerous-structures-characterize-si-non-serializability.md)
- [No starvation under wait-die/wound-wait with retained timestamps (optional liveness)](no-starvation-under-wait-die-wound-wait-with-retained-timest.md)
- [Cyclic restart in priority-based deadlock prevention](cyclic-restart.md)
- [A second wait-die abort on renewed conflict](wait-die-renewed-conflict.md)
- [Starvation under wait-die without its liveness assumptions](starvation-under-wait-die-without-its-liveness-assumptions.md)
- [Write-ahead logging and undo/redo crash recovery](write-ahead-logging-and-undo-redo-crash-recovery.md)
- [View serializability, polygraphs, and multiversion isolation](view-and-multiversion-serializability/README.md)
- [Wait-die for exclusive-lock conflicts](wait-die-conflict-rule.md)
- [Wound-wait for exclusive-lock conflicts](wound-wait-conflict-rule.md)
- [Wait-die permits waiting only for a younger holder](wait-die-wait-direction.md)
- [Wound-wait permits waiting only for an older holder](wound-wait-wait-direction.md)
