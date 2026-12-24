# No starvation under wait-die/wound-wait with retained timestamps (optional liveness)

This node collects the liveness assumptions under which the wait-die and wound-wait schemes prevent starvation, as
statements separate from their deadlock freedom.

## Expansion

1. **Deadlock freedom.** Relate every wait-for edge in a snapshot to a current request–holder conflict governed by the scheme. Apply the local direction lemmas to show that timestamps strictly increase along wait-for edges under wait-die and strictly decrease under wound-wait. Use these inequalities to rule out circular wait in both schemes.
2. **No starvation.** State and prove sufficient hypotheses for every transaction eventually to commit. Account for each proposed condition: only finitely many transactions with a smaller timestamp than any given transaction ever exist (for example, with an increasing clock started at a fixed time and finitely many arrivals in each bounded interval); each attempt issues finitely many lock requests and takes finitely many steps between them; a transaction that holds all its requested locks commits; only scheme-induced rollbacks abort transactions; and the lock manager grants a released lock to some waiting transaction when there is one. Determine what additional scheduling, restart, or lock-grant progress is needed for the conclusion.
3. **Limits of weaker hypotheses.** Give executions showing that weak fairness of lock-manager actions alone does not ensure eventual commit, that a transaction can commit without previously becoming the oldest active transaction, and that an external abort on every attempt once the transaction holds its requested locks can prevent it from ever committing.

- Statement prerequisite: Define weak and strong fairness of actions on executions indexed by the natural numbers.

## Depends on


- [Wait-for relation](../../concurrent-systems-and-protocols/mutual-exclusion-and-deadlock/deadlock-and-circular-wait/waits-for.md)
- [Circular wait](../../concurrent-systems-and-protocols/mutual-exclusion-and-deadlock/deadlock-and-circular-wait/circular-wait.md)
- [Wait-die for exclusive-lock conflicts](wait-die-conflict-rule.md)
- [Wound-wait for exclusive-lock conflicts](wound-wait-conflict-rule.md)

## Proof depends on

- [Wait-die permits waiting only for a younger holder](wait-die-wait-direction.md)
- [Wound-wait permits waiting only for an older holder](wound-wait-wait-direction.md)

## Sources

- A. Silberschatz, H. F. Korth and S. Sudarshan, *Database System Concepts*, 7th edition, Chapter 18 slide 18.23 (wait-die and wound-wait; a rolled-back transaction restarts with its original timestamp, so older transactions have precedence and starvation is avoided). <https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf>
- ECS165A Chapter 17 Concurrency Control slides (UC Davis), slide 10 (wait-die and wound-wait by timestamp priority; restart with the original timestamp). <https://expolab.org/ecs165a-winter2020/lectures/chapter17.pdf>
