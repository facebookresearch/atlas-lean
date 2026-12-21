# Data races and allowed executions in C11

In a C11 candidate execution, two accesses *conflict* if they use the same
location and at least one writes. A *data race* is a conflict between distinct
events in different threads, at least one of them non-atomic, with neither event
happening before the other. This tests whether the events are atomic, not the
declared type of their location.

The thread convention matters for initialization. For conflict relation $C$,
Definition 10 of Batty, Donaldson and Wickerson displays the race relation as

$$
C\setminus(\mathit{hb}\cup\mathit{hb}^{-1}\cup(A\times A)\cup\mathit{thd}).
$$

Their Definition 5 puts only non-initial events in $\mathit{thd}$, so read
literally this relation contains the pair $(i,i)$ for each initial event $i$
whenever $\mathit{hb}$ is irreflexive. This page instead uses the
different-thread test in their commentary to Definition 10: both events must lie
outside $I$, in different $\mathit{thd}$ classes. The explicit requirement that
the events be distinct also appears in Batty et al. (2011), §2.2. In particular,
a candidate whose non-initial events form a single $\mathit{thd}$ class has no
data race.

A candidate is *faulty* if and only if it is consistent and contains a data race.
Let $B$ be a program's set of basic executions and $\mathcal X$ the set of all
executions. If some $X\in B$ has a witness $w$ making $(X,w)$ faulty, the
program has undefined behaviour: its allowed set is $\mathcal X$.
Otherwise the allowed set is

$$
\{X\in B\mid \exists w,\ (X,w)\text{ is consistent}\}.
$$

This second case includes $B=\varnothing$.

## Depends on

- [C11 executions and event labels](c11-executions.md)
- [C11 candidate executions and well-formed witnesses](c11-candidate-executions.md)
- [Synchronization and visibility in C11](c11-synchronization-and-visibility.md)
- [Consistency of C11 candidate executions](c11-consistency.md)

## Sources

- M. Batty, A. F. Donaldson and J. Wickerson, [*Overhauling SC Atomics in C11 and OpenCL*](https://johnwickerson.github.io/papers/openclmm.pdf), POPL 2016, authors' copy dated 2015-11-04, §2.2, Definition 5 and the paragraph on basic executions, pp. 3–4; §2.3, Definition 10 and its commentary (conflict and race), p. 5, and Definitions 12–13 (fault and allowed set), p. 6.
- M. Batty, S. Owens, S. Sarkar, P. Sewell and T. Weber, [*Mathematizing C++ Concurrency*](https://www.cl.cam.ac.uk/~pes20/cpp/popl085ap-sewell.pdf), POPL 2011, authors' Cambridge copy, §2.2 (distinct events, thread and atomicity tests for data races and the implication for undefined behaviour in the C++0x model).
