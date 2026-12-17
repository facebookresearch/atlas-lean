# Correctness for quiescent sequential consistency is undecidable

Quiescent sequential consistency judges a concurrent object only at quiescent points, where no operation is pending, while keeping each process's own events in order. Deciding whether every behavior of a finite-state implementation is allowed by a finite-state sequential specification under this condition is undecidable, in contrast to plain quiescent consistency.

**Setting (Dongol and Hierons).** Events are invocations and responses of operations, each belonging to one of finitely many processes. A run is *sequential* if it is empty or alternates an invocation with its matching response, starting with an invocation (and may end with a pending invocation), and *legal* if its projection onto each process is sequential, so that each process has at most one pending invocation. Implementations $\mathcal{Q}$ and specifications $\mathcal{S}$ are finite automata over these events, with the source's Assumptions 1–4: the set of processes is fixed and finite, every run of $\mathcal{S}$ is sequential, all runs of $\mathcal{S}$ and of $\mathcal{Q}$ are legal, and a path of either automaton from its initial state is quiescent exactly when it ends in a final state. An invocation in a trace is *pending* if no later event is its matching response; a trace is *quiescent* if it has no pending invocation, and *end-to-end quiescent* if it is quiescent and no nonempty proper prefix of it is quiescent. A quiescent trace $\sigma = \sigma_1 \sigma_2 \cdots \sigma_m$ with every $\sigma_i$ end-to-end quiescent is *allowed by $\mathcal{S}$ under quiescent sequential consistency (QSC)* if there are permutations $\sigma'_i$ of the $\sigma_i$ that preserve, for every process, the order of that process's events, such that $\sigma'_1 \sigma'_2 \cdots \sigma'_m$ is a trace of $\mathcal{S}$. The *correctness problem* asks whether every behavior of the implementation is allowed by the specification, formally, whether the language of $\mathcal{Q}$ with quiescent points marked is contained in the closure of the language of $\mathcal{S}$ under the rewrites that QSC permits.

**Theorem (Dongol and Hierons).** The correctness problem for quiescent sequential consistency is undecidable.

For quiescent consistency without the per-process order constraint, the same paper shows correctness decidable, coNP-hard and in EXPSPACE, and in PSPACE when the number of events between quiescent points is bounded; the membership problem for a single trace is NP-complete.

## Depends on


- [Sequential consistency of concurrent histories](../shared-memory-objects/shared-memory-synchronization/sequential-consistency-of-concurrent-histories.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Commutation closure for quiescent sequential consistency](qsc-commutation-closure.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Equal decoded projections detect Post correspondence solutions](qsc-pcp-equal-projections.md)
- [The comparison language's closure detects unequal projections](qsc-unequal-projections-closure.md)

## Expansion

QSC allows swaps across processes but not within one process or across a quiescence marker. When two processes have events, independence is nontransitive: an event of the first process is independent of an event of the second in both directions, but not of itself. Lemma 5 gives undecidability of inclusion for general rational trace languages with nontransitive independence; that result does not establish undecidability for legal implementations and sequential specifications.

The PCP language calculation in Lemma 13 detects a solution by equality of the two decoded projections of the unwrapped word. The comparison construction preceding Lemma 14 detects inequality in the commutation closure of its unwrapped language, not in the ordinary language of sequential representatives. The full reduction requires a wrapper that keeps each nonempty implementation history in one end-to-end quiescent block without overlapping invocations on a process. The source's wrapper shares a process with encoded operations, so a wrapped word need not be legal, and placing the wrapper pair at the end of a specification representative need not preserve that process's event order. The reduction must verify Assumptions 1–4 for the resulting automata, account for the empty history, and show that the marked QSC closure of the sequential specification admits precisely the nonempty implementation histories with unequal decoded projections. This last equivalence connects correctness to the absence of a PCP solution.

## Sources

- Brijesh Dongol and Robert M. Hierons, "Decidability and complexity for quiescent consistency and its variations", Information and Computation 257, pp. 1–21, 2017, <https://doi.org/10.1016/j.ic.2017.09.012>; the definitions of quiescent and end-to-end quiescent traces and of the membership and correctness problems in Section 3, "Quiescent consistency", Theorem 1 (membership) in Section 4 and Theorems 3 to 6 (correctness for quiescent consistency) in Section 5, Definitions 7 and 8 (quiescent sequential consistency), and Theorem 10 in Section 8.1 of Section 8, "Correctness for quiescent sequential consistency" of arXiv:1511.08447v1, read at <https://arxiv.org/abs/1511.08447v1>.
