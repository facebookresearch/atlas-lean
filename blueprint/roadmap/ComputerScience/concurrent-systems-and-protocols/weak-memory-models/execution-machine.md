# Execution Machine

Issue events in program order, with LOCK'd instructions bracketed by acquisition and release.
Every storage transition, including propagation and the lock guards, is taken by `abstractMachine`.
Other processors can still enqueue stores while the lock is held, as the storage rules permit.
