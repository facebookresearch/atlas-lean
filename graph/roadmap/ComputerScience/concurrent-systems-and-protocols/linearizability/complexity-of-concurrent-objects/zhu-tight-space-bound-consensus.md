# Zhu's n − 1 register lower bound for consensus

Every randomized wait-free or obstruction-free protocol that solves consensus among $n$ processes communicating only through read/write registers uses at least $n-1$ registers; previously known protocols of this kind use at least $n$ registers.

**Theorem (Zhu, 2016).** Consider $n$ asynchronous processes with distinct identifiers that communicate only by reading and writing shared registers, any of which may crash. In the consensus problem each process has a private binary input value $v_i \in \{0, 1\}$, and each nonfaulty process that outputs must output a single value such that no two processes output different values (agreement) and every output is the input value of some process (validity); these two conditions must hold in every execution. If a protocol solves consensus among $n$ processes and is obstruction-free, in the sense used by the lower bound that from every reachable configuration each process has *some* solo continuation in which it outputs after finitely many of its own steps (for deterministic protocols this is the unique solo path; for randomized wait-free protocols it is a positive-probability sequence of coin outcomes), then the protocol uses at least $n - 1$ registers. The bound does not need every solo path of a randomized protocol to terminate, only one terminating solo continuation from each reachable configuration.

## Expansion

A space lower bound of this kind is proved by a covering argument. From configurations in which several processes are poised to write to distinct registers (they *cover* those registers), a block of writes obliterates every trace that other processes left in the covered registers; combining such blocks with solo executions, whose existence is guaranteed by obstruction-freedom, one builds two executions that some process cannot distinguish but in which different values are decided, contradicting agreement. The randomized wait-free case reduces to the same argument, since every execution step taken with nonzero probability can be viewed as a nondeterministic choice, so a randomized wait-free protocol has terminating solo executions from every reachable configuration.

The earlier bounds were $\Omega(\sqrt{n})$ registers in general (Fich, Herlihy and Shavit) and $\Omega(n)$ registers for anonymous processes.

Key unstated prerequisites needed before this node is ready for formalization:

- Asynchronous shared-memory executions with crash failures, and the definitions of obstruction-freedom and randomized wait-freedom, including the reduction of the latter to nondeterministic solo termination
- Covering configurations and block writes over read/write registers, and the indistinguishability lemma used to splice executions
- The consensus problem with agreement and validity required in every execution

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Valency arguments for consensus](../../shared-memory-objects/valency-arguments-for-consensus.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Valency arguments for consensus](../../shared-memory-objects/valency-arguments-for-consensus.md)
- [Registers have consensus number one](../../shared-memory-objects/registers-have-consensus-number-one.md)

## Sources

- Leqi Zhu, "A tight space bound for consensus", *Proceedings of the 48th Annual ACM Symposium on Theory of Computing (STOC 2016)*, 2016, pp. 345–350, [https://doi.org/10.1145/2897518.2897565](https://doi.org/10.1145/2897518.2897565) (main theorem, stated in the abstract).
- Leqi Zhu, "A Tight Space Bound for Consensus", *SIAM Journal on Computing* 50(3), 2021, pp. STOC16-18–STOC16-29, [https://doi.org/10.1137/16M1096785](https://doi.org/10.1137/16M1096785) (journal version; main theorem, stated in the abstract).
