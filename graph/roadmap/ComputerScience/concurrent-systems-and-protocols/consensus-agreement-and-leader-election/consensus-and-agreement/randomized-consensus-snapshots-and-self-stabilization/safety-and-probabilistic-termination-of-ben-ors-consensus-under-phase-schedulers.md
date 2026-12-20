# Safety and probabilistic termination of Ben-Or's consensus under phase schedulers

Here a *phase* means one full round of [Ben-Or's randomized consensus protocol](../ben-or-consensus/ben-or-protocol.md): the report exchange followed by the proposal exchange. Aguilera and Toueg call each exchange a phase. The crash bound here is $t$, denoted by $f$ in the protocol.

In Ben-Or's binary consensus protocol with $n > 2t$ processes, quorums of size $n - t$ and crash faults, every run satisfies agreement and validity deterministically, and if at the start of a phase all processes that have not crashed hold the same estimate, every correct process decides it in that phase.

Against an adversary that fixes each phase's quorums from the state at the phase boundary before coins are flipped, the probability that not all correct processes have decided after $k + 1$ phases is at most $(1 - 2^{-n})^k$ with independent local coins and at most $2^{-k}$ with a common coin; in both cases termination occurs with probability $1$.

## Depends on

- [Ben-Or's randomized consensus protocol](../ben-or-consensus/ben-or-protocol.md)
- [Asynchronous message-passing systems](../../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Fail-stop, omission and Byzantine faults](../../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Proof depends on

- [Uniqueness of the proposed bit in a Ben-Or round](../ben-or-consensus/ben-or-proposal-uniqueness.md)
- [A Ben-Or decision locks the next round](../ben-or-consensus/ben-or-decision-lock.md)
- [Correct processes decide in a locked Ben-Or round](../ben-or-consensus/ben-or-correct-decisions.md)

## Related topics

- [Correctness of Ben-Or's randomized consensus protocol](../ben-or-consensus/ben-or-correctness.md) uses independent local coins against a strong adversary. Neither geometric bound nor the common-coin variant is part of that theorem.

## Sources

- Michael Ben-Or, "Another Advantage of Free Choice (Extended Abstract): Completely Asynchronous Agreement Protocols", Proceedings of the Second Annual ACM Symposium on Principles of Distributed Computing (PODC '83), 1983, Protocol A and Theorem 1 (not read; unverified).
- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012), §4 and Figure 1 (terminology), §5.1, Lemmas 1 and 2 (report supports and proposal collections), §5.2, Corollary 4 and Theorem 1 (locked rounds and the separate local-coin result). The phase-boundary restriction, geometric bounds and common-coin claim are specific to this page, not results attributed to these sources.
