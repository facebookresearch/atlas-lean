# Lock Sharing System

A lock-sharing system: a family of processes with pairwise disjoint states
and actions (enforced by the dependent typing `S p` and `Act p`, which keeps
each process's states and actions in its own type), a partition of all actions
into controllable actions (`control`) and uncontrollable ones (its complement),
and a shared pool `T` of locks, which processes may share: every lock is used
by some process, so `T` is the union of the processes' lock sets.
