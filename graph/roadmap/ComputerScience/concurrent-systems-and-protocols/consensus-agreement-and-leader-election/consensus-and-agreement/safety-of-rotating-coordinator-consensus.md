# Safety of rotating-coordinator consensus

Consider Chandra and Toueg's rotating-coordinator consensus algorithm for $n$ processes in an asynchronous system with reliable channels, in which fewer than $\lceil n/2 \rceil$ processes crash (a strict majority of the processes is correct) and processes communicate by [reliable broadcast](../../replication-and-consistency/reliable-broadcast.md). Take an execution of the algorithm with a failure detector history permitted by a detector of class $\Diamond\mathcal{S}$ (see [failure detector classes](failure-detector-classes.md)) in which all correct processes propose a value and every correct process takes steps at arbitrarily late times. Then every finite prefix of the execution satisfies:

- *uniform agreement*: no two processes, correct or not, decide differently;
- *uniform integrity*: every process decides at most once, a decision being the first delivery of a decision request by reliable broadcast after the process's own proposal; and
- *uniform validity*: every decided value was proposed by some process at a strictly earlier step.

This is a safety statement: it does not say that every correct process decides.

## Sources

- T. D. Chandra and S. Toueg, "Unreliable failure detectors for reliable distributed systems", *Journal of the ACM* 43(2):225–267, 1996, Section 6.2, Figure 6, Lemma 6.2.1 and Theorem 6.2.3
