# Clocked resetting machine

Use the following counter-machine convention. A machine with $n$ counters, where $n$ is a positive integer, has a finite nonempty set of locations, one initial location, and one instruction at each location. Counter values are nonnegative integers. For $1\le j\le n$, an instruction can increment counter $j$ and jump, decrement counter $j$ and jump, or test whether counter $j$ is zero and jump to the corresponding branch target without changing any counter. A decrement at zero has no successor. All jump targets are machine locations, and the two targets of a test may coincide. A configuration consists of a location and the counter values. An execution is a sequence of configurations following these instruction steps; a computation is an execution starting at the initial location with all counters zero.

Let $C$ be a two-counter machine with location set $L$ and initial location $\ell_1$ that is not the target of any instruction of $C$. For $F\subseteq L$, the clocked resetting machine $C'$ has three counters and initial location $\ell_1$. At each location in $L\setminus F$, it executes the instruction of $C$ on the first two counters, routing each possible destination through a fresh location that increments the third counter before jumping to that destination. At each location in $F$, it enters a clearing routine instead of executing the instruction of $C$. The routine uses fresh locations to test and decrement counters $1,2,3$ in that order, advancing to the next counter only when the current one is zero. After the last counter is zero, it returns to $\ell_1$. Entry into the routine leaves the counters unchanged and can be implemented by a zero test with identical targets.

## Depends on

None.

## Proof depends on

None.

## Sources

- Pierre Ganty and Rupak Majumdar, "Algorithmic verification of asynchronous programs", ACM Transactions on Programming Languages and Systems 34(1), Article 6, 2012, doi:10.1145/2160910.2160915; arXiv:1011.0551v3, Section 7.5, Definition 7.9 and the construction at the start of the proof of Theorem 7.11, pp. A:35–A:37.
