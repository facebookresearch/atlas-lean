# Loop-free path

A state sequence $s_0, s_1, \dots$ of a transition system is a loop-free path of length $n$ if each consecutive pair $s_i, s_{i+1}$ with $i < n$ is joined by a transition with some label, and the $n + 1$ states $s_0, \dots, s_n$ at indices $0$ through $n$ are pairwise distinct. A path of length zero visits only its first state, and states after index $n$ are unconstrained. A transition relation is the case of a single label.

## Remarks

A sequence is a loop-free path of length $n$ exactly when [each consecutive pair is a transition and the states at distinct indices differ](loop-free-path-iff.md). [Contiguous subpaths of loop-free paths are loop-free](subpath.md), and [a path of least length among the paths with the same endpoints is loop-free](shortest-loop-free-path.md). A system is [$P$-safe](is-psafe.md) from a set $I$ of initial states if every state reachable from $I$ satisfies the property $P$.

## Sources

- M. Sheeran, S. Singh and G. Stålmarck, "Checking safety properties using induction and a SAT-solver", *Formal Methods in Computer-Aided Design (FMCAD 2000)*, LNCS 1954, Springer, 2000, pp. 108–125, Section 2.1.
