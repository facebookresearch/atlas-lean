# Bounded release jitter

Let $J$ be a nonnegative real number. A sporadic task has release jitter bounded by $J$ if, for every job of the task, its release time $s$ satisfies $0 \le s-a \le J$, where $a$ is the time of the invocation request and $s$ is the time at which the dispatcher first admits the job to the runnable queue.

## Depends on

- [Constrained-deadline sporadic tasks](constrained-deadline-sporadic-tasks.md)

## Proof depends on

None.

## Sources

- N. Audsley, A. Burns, M. Richardson, K. Tindell and A. J. Wellings, "Applying new scheduling theory to static priority pre-emptive scheduling", Software Engineering Journal 8(5):284–292, 1993; author version: https://www.math.unipd.it/~tullio/RTS/2009/ABRTW-1993.pdf; Section 2 and the opening of Section 4.
