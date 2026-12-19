# Aspnes–Herlihy randomized consensus from atomic registers in polynomial expected time

Asynchronous processes that communicate only by reading and writing atomic registers can reach randomized wait-free binary consensus against a full-information adaptive scheduler with an expected $O(n^2)$ register writes and $O(n^4)$ register reads in total, using a weak shared coin built from a random walk.

**Theorem (Aspnes and Herlihy, 1990).** Consider $n$ asynchronous processes, each starting with an input bit, that communicate by reading and writing atomic (linearizable) registers, each process writing its own registers, and that may flip independent fair local coins; any number of processes may halt. The order in which operations take effect is chosen by an adversary scheduler that knows the protocol, the internal states of all processes, the contents of shared memory and all coin flips made so far, and has unbounded computational power, but cannot predict future coin flips. There is a randomized protocol that is consistent (no two processes decide differently) and valid (the decision is some process's input) in every execution, and in which, against every such adversary, the processes decide after an expected $O(n^2)$ primitive register writes and $O(n^4)$ primitive register reads in total.

## Expansion

The protocol runs in rounds. Each process keeps a preferred value and a round counter in its register, reads all registers, decides when it is a leader and every process within two rounds of it agrees with it, adopts the leaders' value when the leaders agree, and otherwise first withdraws its preference and, at its next step, flips a coin for a new one; this consensus layer is consistent in every execution, and if at each round every process that flips obtains a value fixed before the round with probability at least $\delta$, it terminates within an expected $O(1/\delta)$ rounds. Independent local coins give only $\delta = 2^{-n}$, so they are replaced by a *weak shared coin*: the processes perform a random walk on a shared counter, each adding $\pm 1$ by a fair coin flip and reading the counter, and output heads or tails once the counter leaves $[-Kn, Kn]$ for a constant $K > 1$. The adversary sees every coin flip and may withhold, at any moment, at most one pending increment per process (a process that has flipped but not yet written); conditional on any such pattern of withheld increments, the value a process reads differs from the current value of the walk by less than $n$, so the walk must still cross a barrier at distance $Kn$ with constant probability on each side, which bounds the adversary's influence by a constant independent of $n$ and gives an expected $O(n^2)$ counter updates. The counter cannot be read by comparing collects of mutable $\pm 1$ values: two writers may change and restore their values between two collects that return equal values although the sum was never equal to what is read. The source instead stores in each process's single-writer register a pair consisting of its net contribution and a monotone count of its own writes; a read repeats collects until two consecutive collects return identical write counts in every register, and by the double-collect lemma the sum of the contributions in the second collect is the value of the counter at some instant between the two collects. Each counter update can force at most $O(n)$ further collects of $n$ reads each, so the processes together perform $O(n^2)$ primitive reads between consecutive counter updates, which gives the $O(n^4)$ reads.

Key unstated prerequisites needed before this node is ready for formalization:

- A probabilistic execution model in which an adaptive adversary resolves all nondeterminism except coin flips, and the worst-case expected running time over adversaries.
- The consistency and termination analysis of the round-based consensus layer in terms of the probability that a round's coins agree with a pre-fixed value.
- Gambler's-ruin estimates for a simple random walk with absorbing barriers: hitting probabilities and the $O(K^2 n^2)$ expected absorption time.
- A linearizable shared counter from single-writer registers using double collects.

## Depends on

- [Ben-Or's randomized consensus](../ben-or-s-randomized-consensus.md)
- [Registers have consensus number one](../../shared-memory-objects/registers-have-consensus-number-one.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)

## Proof depends on

- [Ben-Or's randomized consensus](../ben-or-s-randomized-consensus.md)
- [Registers have consensus number one](../../shared-memory-objects/registers-have-consensus-number-one.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)
- [The double-collect lemma](../../shared-memory-objects/the-double-collect-lemma.md)

## Sources

- James Aspnes and Maurice Herlihy, "Fast randomized consensus using shared memory", *Journal of Algorithms* 11(3), 1990, 441–461, [https://doi.org/10.1016/0196-6774(90)90021-6](https://doi.org/10.1016/0196-6774%2890%2990021-6) (model and adversary; the consensus layer; the weak shared coin; the counter built from single-writer registers with monotone write counts; the bounds of $O(n^2)$ writes and $O(n^4)$ reads).
