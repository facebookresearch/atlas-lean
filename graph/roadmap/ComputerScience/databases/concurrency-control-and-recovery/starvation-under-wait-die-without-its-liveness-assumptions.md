# Starvation under wait-die without its liveness assumptions

This node concerns cyclic restart under wait-die when one of two assumptions is dropped:
that a transaction commits once it has all the locks it needs, or that a restart preserves
its timestamp.

## Expansion

- Establish the possibility of cyclic restart despite timestamp retention and weak fairness for lock grants when a transaction that has acquired all its locks need not finish.
- Establish the possibility of cyclic restart when each holder finishes but each restart gives the requester a fresh, larger timestamp.

## Depends on

- [No starvation under wait-die/wound-wait with retained timestamps (optional liveness)](no-starvation-under-wait-die-wound-wait-with-retained-timest.md)
- [Cyclic restart in priority-based deadlock prevention](cyclic-restart.md)
- [Weak and strong fairness](../../concurrent-systems-and-protocols/distributed-execution-models/weak-and-strong-fairness.md)
- [Weakly Fair](../../concurrent-systems-and-protocols/distributed-execution-models/weakly-fair.md)

## Proof depends on

- [A second wait-die abort on renewed conflict](wait-die-renewed-conflict.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, [*Concurrency Control and Recovery in Database Systems*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter3.pdf#page=38), Addison-Wesley, 1987, §3.11, pp. 84–87 (cyclic restart, wait-die and timestamp retention); the bibliographic notes (p. 104) credit timestamp-based prevention to Rosenkrantz, Stearns and Lewis (1978).
