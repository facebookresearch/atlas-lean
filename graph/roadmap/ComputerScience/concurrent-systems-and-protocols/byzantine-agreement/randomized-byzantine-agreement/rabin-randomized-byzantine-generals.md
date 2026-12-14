# Rabin's randomized Byzantine agreement with dealer-shared coins

If a trusted dealer secret-shares a sequence of random coins among n processes before the protocol starts, Rabin's randomized protocol reaches Byzantine agreement with n > 10t, in synchronous and in asynchronous systems, within an expected number of phases bounded by a constant independent of n and t.

**Theorem (Rabin, 1983).** Consider $n$ processes connected pairwise by reliable links, at most $t$ of which are faulty and behave arbitrarily, with $n > 10t$; this is the source's resilience condition for its protocol, and the theorem below is stated under it in both timing models. Each process starts with an initial message (value) and maintains a local phase counter. Before the execution a trusted dealer, which is not one of the processes, chooses an independent uniformly random bit $s_m$ for each lottery $m = 1, 2, \dots$, distributes to every process a share of each $s_m$ by Shamir's threshold secret sharing with threshold larger than $t$, and installs in every process a public-key directory with which shares can be authenticated, so that (a) before the honest processes release their shares of $s_m$, the shares held by the faulty processes give no information about $s_m$, (b) once at least $t + 1$ honest processes have released their authenticated shares, every honest process can reconstruct $s_m$, and (c) faulty processes cannot make an honest process reconstruct a value other than $s_m$. The scheduler, which controls message delays in the asynchronous model, sees the messages sent but not the coin $s_m$ before its shares are released. Then there is a randomized protocol, for the synchronous model and for the asynchronous model with eventual delivery of messages between honest processes, such that in every execution: all honest processes that decide decide the same value (agreement); if all honest processes start with the same value $M$, every honest process decides $M$ (validity); and with probability $1$ every honest process decides, the expected number of phases executed by an honest process before deciding being bounded by a constant independent of $n$ and $t$. In the asynchronous model, phases are counted by the processes' local phase counters (asynchronous rounds), not in real time.

## Expansion

Each phase consists of polling, in which every process sends its current value to all and waits for $n - t$ values, a lottery, in which the processes release their shares of the next coin $s_m$ and reconstruct it, and a decision step, in which a process adopts the plurality value of its poll if its count exceeds a threshold selected by $s_m$, and otherwise a default. Because the coin is unpredictable to the faulty processes and to the scheduler before the polls are fixed, the threshold falls, with probability at least $1/2$ independently of the history, outside the interval in which honest processes could disagree about adopting the plurality value; after such a phase all honest processes hold the same value, which then persists by validity of the polling step. Hence the number of phases until agreement is dominated by a geometric random variable with success probability at least $1/2$, giving a constant expected number of phases; the counting of honest and faulty polls is where $n > 10t$ is used.

Key unstated prerequisites needed before this node is ready for formalization:

- The synchronous and asynchronous message-passing models with Byzantine faults, eventual delivery, and phases counted by local counters.
- Shamir threshold secret sharing and authentication of shares by public-key signatures distributed by the dealer, with the secrecy and reconstruction guarantees (a)–(c).
- The polling, lottery and decision steps of a phase and the counting inequalities under $n > 10t$.
- Domination of the number of phases by a geometric random variable, conditional on the history.

## Depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Proof depends on

- [Ben-Or's randomized consensus](../../consensus-and-agreement/ben-or-s-randomized-consensus.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Sources

- Michael O. Rabin, "Randomized Byzantine generals", *24th Annual Symposium on Foundations of Computer Science (SFCS 1983)*, IEEE, 1983, 403–409, [https://doi.org/10.1109/sfcs.1983.48](https://doi.org/10.1109/sfcs.1983.48) (the agreement protocol with dealer-shared coins, its correctness and the bounded expected number of phases for $n > 10t$).
- Christian Cachin, Klaus Kursawe and Victor Shoup, "Random Oracles in Constantinople: Practical Asynchronous Byzantine Agreement Using Cryptography", *Journal of Cryptology* 18(3), 2005, 219–246, [https://doi.org/10.1007/s00145-005-0318-0](https://doi.org/10.1007/s00145-005-0318-0) (Section 1.1, on coins predistributed by a dealer using secret sharing, following Rabin).
