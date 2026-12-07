# Global steps

A global step is a step of one process: process `p` takes a local step
with `(a, op)` while every other process keeps its local configuration. The result is a global
configuration, so its owned-lock sets are disjoint: in particular, a process acquiring a lock
held by another process has no global step.
