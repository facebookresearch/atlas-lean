# Bakery starvation free

On a run under `Fair`, a process requesting entry (at `read`, `write`,
`doorway`, `waitChoosing` or `waitNumber`) reaches its critical section.
`Fair` requires every process to keep requesting entry; use
`bakery_starvation_free_of_weakFair` when a process may stay in `ncs`.
