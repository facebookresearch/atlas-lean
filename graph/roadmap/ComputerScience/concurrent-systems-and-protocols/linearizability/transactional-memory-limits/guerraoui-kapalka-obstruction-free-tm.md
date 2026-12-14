# Guerraoui–Kapałka: obstruction-free transactional memory has consensus number 2 and is not strictly disjoint-access-parallel

Obstruction-free software transactional memory is equivalent to fail-only consensus, so its consensus number is exactly $2$: it cannot be built from registers alone but needs nothing as strong as compare-and-swap. No such memory is strictly disjoint-access-parallel.

**Theorem (Guerraoui and Kapałka, 2008).** Consider an asynchronous shared-memory system of $n$ processes, any $n-1$ of which may crash, with atomic registers and wait-free base objects. A software transactional memory (STM) lets transactions read and write transactional variables and request commit; every operation invoked by a correct process returns, within finitely many of its own steps, a response (a value, an acknowledgment, a commit, or an abort), so the STM is wait-free at the level of operations; it may answer any operation with an abort, after which the transaction is aborted, and its committed transactions must be serializable. A transaction is *forcefully aborted* if it is aborted without having requested to abort, and it *encounters step contention* if some other process takes a step after its first event and before its commit or abort. An STM is *obstruction-free* (an OFTM) if every forcefully aborted transaction encounters step contention; together with operation-level termination this is a nontriviality condition, since an object that never responds would satisfy the abort condition vacuously. *Fail-only consensus* is the object with operation $\mathrm{propose}(v)$ returning a value or $\bot$, such that every invocation by a correct process returns, no two invocations return different non-$\bot$ values (agreement), every non-$\bot$ value returned was proposed (fo-validity), an invocation returns $\bot$ only if it encounters step contention, and a process that receives $\bot$ may invoke $\mathrm{propose}$ again.

1. The consensus number of an OFTM equals $2$: OFTMs and registers solve consensus among $2$ processes but not among $3$. In particular an OFTM cannot be implemented from registers alone.
2. For STMs with at least $3$ processes and at least $4$ transactional variables, no OFTM is *strictly disjoint-access-parallel*, that is, satisfies: whenever two transactions conflict on a base object (both access it and at least one of the accesses modifies it), they both access some common transactional variable.

Both results continue to hold for OFTMs that ensure the stronger opacity condition, and for the paper's weaker variants of obstruction-freedom based on interval contention.

## Expansion

Part 1 goes through *fail-only consensus* (fo-consensus), whose propose operation may return $\bot$ (abort) but only under step contention, and which satisfies agreement and fo-validity. An OFTM implements fo-consensus (Lemma 6): a transaction reads a transactional variable $V$ and writes its proposal if $V$ is still empty, deciding the committed value. Conversely, fo-consensus objects and registers implement an OFTM (Lemma 7) by a DSTM-like scheme in which unbounded arrays of fo-consensus objects replace the compare-and-swap pointers used for ownership and transaction status. Fo-consensus cannot implement $3$-process consensus (Theorem 8), by a valency argument: at a critical bivalent configuration the three processes must all be poised on the same fo-consensus object, and two of them proposing concurrently and aborting is invisible to the third. Combined with the cited fact that fo-consensus and registers solve $2$-process consensus, this gives consensus number $2$ (Corollary 10).

Part 2 (Theorem 12) considers a transaction $T_1$ reading $w, z$ and writing $x, y$, run solo, and transactions $T_2$ (reading $x$, writing $w$) and $T_3$ (reading $y$, writing $z$) executed while $T_1$'s process is suspended. Some critical step of $T_1$ separates suspensions after which neither of $T_2, T_3$ sees $T_1$'s writes from those after which one does; running $T_2$ before that step and $T_3$ after it, strict disjoint-access-parallelism forces the two to be indistinguishable to $T_1$, contradicting serializability. The conference paper gives proof sketches for Lemma 7 and Theorem 12 and defers the full proofs to the full version.

Key unstated prerequisites needed before this node is ready for formalization:

- The STM model: transactions, transactional variables, forceful aborts, step contention and serializability (and opacity)
- Fail-only consensus and its equivalence with OFTMs
- Valency arguments for consensus from fo-consensus and registers, and the fact that fo-consensus solves 2-process consensus
- Conflicts on base objects and the definition of strict disjoint-access-parallelism

## Depends on

- [Consensus number](../../shared-memory-objects/consensus-number.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)

## Proof depends on

- [Consensus number](../../shared-memory-objects/consensus-number.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Registers have consensus number one](../../shared-memory-objects/registers-have-consensus-number-one.md)
- [FIFO queues have consensus number two](../../shared-memory-objects/fifo-queues-have-consensus-number-two.md)
- [Valency arguments for consensus](../../shared-memory-objects/valency-arguments-for-consensus.md)

## Sources

- Rachid Guerraoui and Michał Kapałka, "On obstruction-free transactions", *Proceedings of the 20th Annual ACM Symposium on Parallelism in Algorithms and Architectures (SPAA 2008)*, 2008, pp. 304–313, [https://doi.org/10.1145/1378533.1378587](https://doi.org/10.1145/1378533.1378587) (Section 2, model; Definitions 1 and 11; Lemmas 6 and 7; Theorem 8; Corollary 10; Theorem 12; Section 6, scope).
