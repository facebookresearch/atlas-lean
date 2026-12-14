# Laws of order: linearizable strongly non-commutative methods and mutual exclusion require read-after-write or atomic write-after-read

Every deadlock-free mutual exclusion lock, and every linearizable implementation of a strongly non-commutative method such as stack pop, work-stealing take or compare-and-swap, must perform a read-after-write or an atomic write-after-read in some solo execution of the method.

**Theorem (Attiya, Guerraoui, Hendler, Kuznetsov, Michael and Vechev, 2011).** Programs are parallel compositions of deterministic sequential processes over a global memory $G$, with reads and writes of single locations and with atomic sections (an atomic section of process $p$ excludes all other processes). A process $p$ performs a *read-after-write* (RAW) in an execution $\pi$ if $p$ writes some location $A$ and later reads a location $B \ne A$ without accessing $B$ in between; it performs an *atomic write-after-read* (AWAR) if, inside one atomic section of $p$, $p$ reads a location and later writes a location. A *complete sequential execution* of a method $m$ by $p$ is a well-formed execution whose history consists of one complete invocation of $m$ by $p$ (other processes take only steps that do not touch $G$).

1. (Mutual exclusion.) If a program is a deadlock-free mutual exclusion implementation for at least two processes, then every complete sequential execution $\pi$ of $\mathit{lock}_p$ by a process $p$ contains a RAW or an AWAR by $p$.
2. (Linearizable objects.) Let $\mathit{Spec}$ be a deterministic, prefix-closed sequential specification (no two of its histories have a longest common prefix ending in an invocation), and let $m_1$ be *strongly non-commutative* in $\mathit{Spec}$: there are a method $m_2$ (possibly $m_1$), a complete sequential history $\mathit{base} \in \mathit{Spec}$, complete invocations $s_1, s_4$ of $m_1$ with equal invocations and different responses, and complete invocations $s_2, s_3$ of $m_2$ with equal invocations and different responses, issued by a different process than $s_1$, such that $\mathit{base}\cdot s_2\cdot s_4 \in \mathit{Spec}$ and $\mathit{base}\cdot s_1\cdot s_3 \in \mathit{Spec}$. If a program is a linearizable implementation of $\mathit{Spec}$ whose sequential histories are exactly $\mathit{Spec}$, then some complete sequential execution of $m_1$ by some process $p$ contains a RAW or an AWAR by $p$; more precisely, one of the sequential executions of $s_1$ or $s_4$ by its process, run solo after a sequential execution of $\mathit{base}$ (the specific witnesses above), contains one. The conclusion is not claimed for an arbitrary solo call of $m_1$ outside these witness executions.

Stack pop, the take and steal methods of work stealing, and compare-and-swap are strongly non-commutative.

## Expansion

Both parts are proved by contradiction from a solo execution $\pi$ of the method that contains neither pattern. Let $t_w$ be the first global write of $\pi$ and consider its maximal atomic cover. Without AWAR, no global read precedes $t_w$ inside that atomic section; without RAW, after $t_w$ the process reads no location other than the one it wrote unless it has written it first. Hence everything $p$ observes before $t_w$ comes from memory it has not yet changed, and everything after $t_w$ is determined by its own writes. One can therefore pause $p$ just before $t_w$, run a second process to completion (it sees no trace of $p$), and then let $p$ finish exactly as in its solo run. For mutual exclusion both processes end up in the critical section; for linearizable objects the resulting history has two possible linearizations, and strong non-commutativity together with determinism shows that neither is consistent with the responses. A preliminary step shows that the solo run must contain a global write at all.

The model is the paper's small-step semantics with strong atomicity; for part 2 the method responses of solo executions are determined by the global memory at their start (the paper's Fact 1), which uses determinism of processes and the absence of shared accesses outside methods.

Key unstated prerequisites needed before this node is ready for formalization:

- Executions, histories and well-formedness for programs with atomic sections, including maximal atomic covers
- The RAW and AWAR predicates and complete sequential executions of a method
- Deterministic sequential specifications and strong non-commutativity, with the proofs that stack pop, work-stealing take and steal, and compare-and-swap are strongly non-commutative
- Linearizability of a set of histories with respect to a prefix-closed specification

## Depends on

- [Linearizability](../../shared-memory-objects/linearizability.md)
- [Prefix-closed and total sequential specifications](../../shared-memory-objects/sequential-specifications-of-objects.md)
- [The mutual exclusion problem](../../mutual-exclusion-problem/the-mutual-exclusion-problem.md)

## Proof depends on

- [Linearizability](../../shared-memory-objects/linearizability.md)
- [Prefix-closed and total sequential specifications](../../shared-memory-objects/sequential-specifications-of-objects.md)
- [The mutual exclusion problem](../../mutual-exclusion-problem/the-mutual-exclusion-problem.md)

## Sources

- Hagit Attiya, Rachid Guerraoui, Danny Hendler, Petr Kuznetsov, Maged M. Michael and Martin Vechev, "Laws of order: expensive synchronization in concurrent algorithms cannot be eliminated", *Proceedings of the 38th Annual ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 2011)*, 2011, pp. 487–498, [https://doi.org/10.1145/1926385.1926442](https://doi.org/10.1145/1926385.1926442) (Definitions 3.3, 3.4, 5.1 and 5.2; Theorem 4.2; Theorem 5.3; Lemmas 6.2, 6.4 and 6.6).
