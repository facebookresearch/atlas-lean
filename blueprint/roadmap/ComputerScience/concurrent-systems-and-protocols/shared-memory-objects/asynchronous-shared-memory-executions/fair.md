# Fair infinite shared-memory executions

Fairness requires a process to perform atomic operations at arbitrarily late positions
unless it has halted or crashed. A crash itself is not an atomic operation.
This constrains infinite schedules; it does not assume that every execution is fair.
A finite execution is fair when all processes have stopped, as in `FiniteExecution.Fair`.
