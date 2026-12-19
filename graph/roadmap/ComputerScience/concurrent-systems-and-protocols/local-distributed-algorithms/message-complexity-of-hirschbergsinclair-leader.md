# Message complexity of Hirschberg–Sinclair leader election

On a bidirectional ring of $n$ processes with distinct identifiers, the Hirschberg–Sinclair algorithm, in which each candidate probes in both directions to distances $1, 2, 4, \dots$ and survives a phase only if no larger identifier lies within the probed distance, elects the process with the maximum identifier using $O(n \log n)$ messages.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Define a bidirectional ring of $n$ processes with reliable message execution as the asynchronous message-passing model whose network is a cycle with a channel in each direction between neighbours, in which an execution is admissible when every process takes infinitely many computation steps or reaches a halting state and every message sent is eventually delivered (Aspnes, 2026, arXiv:2001.04235v6, §2.1, p. 8, §2.1.2 and §2.2, p. 10).
- Prove that in the Hirschberg–Sinclair algorithm the process with the maximum identifier survives every phase (stated without proof in Aspnes, 2026, arXiv:2001.04235v6, §5.2.2, p. 37).
- Prove that in the last phase, in which a surviving process probes all the way around the ring, exactly one process receives its own probe back and declares itself leader (stated without proof in Aspnes, 2026, arXiv:2001.04235v6, §5.2.2, p. 37).
- Prove that for every $k\ge1$ every process that sends probes to distance $2^k$ won phase $k-1$, so that the processes sending such probes are pairwise at least $2^{k-1}$ apart and there are at most $n/2^{k-1}$ of them (stated without proof in Aspnes, 2026, arXiv:2001.04235v6, §5.2.2, p. 37).
- Prove that in phase $k$ the two probes of one sender, each travelling at most $2^k$ hops out and $2^k$ hops back, account for at most $4\cdot2^k$ messages (used without proof in Aspnes, 2026, arXiv:2001.04235v6, §5.2.2, p. 37).

## Sources

- D. S. Hirschberg and J. B. Sinclair, "Decentralized extrema-finding in circular configurations of processors", *Communications of the ACM* 23(11):627–628, 1980
- J. Aspnes, *Notes on Theory of Distributed Systems*, Yale University, 2020, <https://arxiv.org/abs/2001.04235>
- arXiv:2001.04235v6 (2026), read; the step locators follow this version.
