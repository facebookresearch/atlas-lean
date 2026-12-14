# Aspnes's lower bound on coin flips for randomized consensus against an adaptive adversary

Against an adaptive adversary, every t-resilient asynchronous randomized consensus protocol for t ≥ 3 in the atomic-register model, or a model that registers simulate while preserving the adversary's view of coin flips, performs an expected Ω((t−1)²/log²(t−1)) local coin flips; wait-free consensus for n ≥ 4 processes needs Ω(n²/log² n) total work.

**Theorem (Aspnes, 1998).** Consider $n$ processes, at most $t$ of which may fail by halting, with $3 \le t \le n - 1$, in the asynchronous shared-memory model with atomic registers, or in any model of shared objects that atomic registers can simulate deterministically by a simulation that preserves the semantics the adversary needs: each simulated operation is carried out by atomic register operations, the simulation adds no random choices, and the adversary that schedules the register operations observes, at each point, at least what it would observe in the simulated model (in particular, the outcomes of all coin flips made so far). Counters and unit-cost atomic snapshot objects are examples given in the source. All random choices are local coin flips of the processes, each with an arbitrary distribution and range, and all other nondeterminism (scheduling and failures) is resolved by an adaptive adversary that observes the whole execution, including the outcomes of all coin flips made so far. A randomized consensus protocol for input bits must satisfy agreement (all correct processes decide the same value with probability $1$), nontriviality (for each value $v$ some inputs and some adversary make all correct processes decide $v$ with probability $1$) and termination (all correct processes decide with probability $1$); validity implies nontriviality, so the bound applies to protocols with validity. Then, against a worst-case adaptive adversary, every $t$-resilient consensus protocol performs an expected

$$
\Omega\left( \left( \frac{t - 1}{\log (t - 1)} \right)^{2} \right)
$$

local coin flips, where a local coin flip is one random choice of a process (of arbitrary finite range and distribution), and consecutive random choices of a process with no shared-memory operation between them are counted as a single flip, since they can be merged into one choice. Since every counted flip is followed by an operation on shared memory or is the last step of a process, this is also a lower bound on total work (the total number of operations of all processes); in particular, wait-free consensus ($t = n - 1$, $n \ge 4$) requires $\Omega(n^2/\log^2 n)$ total work, even with counters or unit-cost atomic snapshots. (For $t \le 2$ the expression is undefined or degenerate, and no bound is claimed.)

## Expansion

The proof has two parts. The first is a lower bound for collective coin-flipping games: local coins are generated one at a time and combined into a global outcome, while an adversary that sees each coin may hide up to $k$ of them, deciding on line. If each outcome keeps probability at least $\delta$ under every adversary, the worst-case expected length of the game is $\Omega(k^2/\log^2(1/\delta))$; the proof bounds, by an inequality involving the hyperbolic tangent, how fast the adversary's control grows with the number of coins, and uses truncation to pass from maximum to expected length. The second part extends the Fischer–Lynch–Paterson argument: starting from a bivalent initial configuration, the adversary keeps the execution bivalent or null-valent, and whenever the protocol relies on randomness to leave a null-valent configuration, the coins involved form a coin-flipping game in which hiding a coin means crashing its process. Solving the resulting recurrences with $\delta$ of order $(t - 1)^{-2}$ gives the bound.

Key unstated prerequisites needed before this node is ready for formalization:

- A formal model of randomized asynchronous executions with an adaptive adversary that controls scheduling and up to $t$ halting failures and observes local coins.
- Collective coin-flipping games, adversaries that hide coins on line, and the lower bound on their expected length.
- Valence for randomized protocols, including null-valent configurations, and the extended Fischer–Lynch–Paterson construction.
- The deterministic simulation argument that transfers the bound to models simulable by atomic registers.

## Depends on

- [Ben-Or's randomized consensus](../ben-or-s-randomized-consensus.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [FLP impossibility of asynchronous consensus with agreement, validity and termination](../../flp-impossibility/flp-impossibility.md)

## Proof depends on

- [Ben-Or's randomized consensus](../ben-or-s-randomized-consensus.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [FLP impossibility of asynchronous consensus with agreement, validity and termination](../../flp-impossibility/flp-impossibility.md)
- [Valency arguments for consensus](../../shared-memory-objects/valency-arguments-for-consensus.md)

## Sources

- James Aspnes, "Lower bounds for distributed coin-flipping and randomized consensus", *Journal of the ACM* 45(3), 1998, 415–450, [https://doi.org/10.1145/278298.278304](https://doi.org/10.1145/278298.278304) (the coin-flipping game lower bound, the consensus lower bound and its consequence for total work).
