# Bracha's local-coin asynchronous Byzantine agreement for n > 3t

In an asynchronous message-passing system with at most t Byzantine processes among n > 3t, Bracha's protocol, built from reliable broadcast, message validation and independent local coins, reaches binary Byzantine agreement with agreement and validity in every execution and termination with probability 1, with expected time exponential in n.

**Theorem (Bracha, 1987).** Consider $n$ processes that communicate over reliable authenticated point-to-point channels in an asynchronous system: every message sent from an honest process to an honest process is eventually delivered, after an arbitrary finite delay chosen by an adversarial scheduler that may see all messages, and the receiver knows the sender. At most $t$ processes are faulty and behave arbitrarily; honest processes flip independent fair local coins whose outcomes the adversary learns only when they are used. Binary Byzantine agreement requires that no two honest processes decide differently, that if all honest processes start with the same bit $b$ then every honest process that decides decides $b$, and that every honest process decides. If $n > 3t$, the source's protocol satisfies:

1. (reliable broadcast) its broadcast primitive guarantees that if an honest process broadcasts $m$ then every honest process eventually delivers $m$ from it; that no two honest processes deliver different messages for the same sender and broadcast instance; and that if one honest process delivers a message for an instance then every honest process eventually delivers it. Faulty senders may still broadcast, and their messages may be delivered;
2. (validation) an honest process accepts a delivered step message only if it could have been sent by an honest process given messages the receiver has already accepted;
3. agreement and validity hold in every execution;
4. in every round, conditional on the history up to the start of the round, the probability that all honest processes adopt the same value in that round is at least $2^{-n}$; hence with probability $1$ every honest process decides, and the expected number of rounds is at most $2^{n}$ (up to a constant factor).

The impossibility of asynchronous Byzantine agreement for $n \le 3t$ (with $t \ge 1$) is already on the main graph and is not part of this statement.

## Expansion

Each round has three steps, each executed by reliably broadcasting a value and waiting for $n - t$ validated messages: in the first a process adopts the majority of the received values; in the second it records a value if more than $n/2$ of the received messages carry it; in the third it decides $v$ if more than $2t$ messages carry the recorded value $v$, adopts $v$ if more than $t$ do, and otherwise adopts the outcome of its local coin. Reliable broadcast and validation reduce Byzantine behaviour to that of processes that may send any value allowed by the protocol but cannot send different values to different honest processes; quorum intersection under $n > 3t$ then shows that honest processes recording a value record the same value, which gives agreement and, together with the counting in the third step, persistence of a decision once some honest process decides.

For termination, in a round in which no honest process adopts a value forced by more than $t$ messages, all honest processes flip coins, and with probability at least $2^{-n}$ all coins agree with each other (and with any forced value), conditional on the history; after such a round all honest processes hold the same value and decide within the next round. The round successes therefore dominate independent Bernoulli trials, which gives termination with probability one and an expected number of rounds exponential in $n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bracha's reliable broadcast with its validity, consistency and totality guarantees under $n > 3t$.
- Validation of step messages against previously accepted messages.
- Quorum intersection arguments for thresholds $n - t$, $n/2$, $2t$ and $t$ under $n > 3t$.
- Conditional per-round success probability of independent local coins and domination by Bernoulli trials.

## Depends on

- [Bracha's Byzantine reliable broadcast](../../replication-and-consistency/bracha-s-byzantine-reliable-broadcast.md)

## Proof depends on

- [Bracha's Byzantine reliable broadcast](../../replication-and-consistency/bracha-s-byzantine-reliable-broadcast.md)
- [Ben-Or's randomized consensus](../../consensus-and-agreement/ben-or-s-randomized-consensus.md)

## Sources

- Gabriel Bracha, "Asynchronous Byzantine agreement protocols", *Information and Computation* 75(2), 1987, 130–143, [https://doi.org/10.1016/0890-5401(87)90054-x](https://doi.org/10.1016/0890-5401%2887%2990054-x) (main result).
- Ittai Abraham, Danny Dolev and Joseph Y. Halpern, "An almost-surely terminating polynomial protocol for asynchronous Byzantine agreement with optimal resilience", *Proceedings of the 27th ACM Symposium on Principles of Distributed Computing (PODC 2008)*, 2008, 405–414, [https://doi.org/10.1145/1400751.1400804](https://doi.org/10.1145/1400751.1400804) (Section 1, on the resilience, almost-sure termination and exponential expected cost of Bracha's protocol, and the impossibility for n ≤ 3t).
- Ittai Abraham, Danny Dolev and Joseph Y. Halpern, "An Almost-Surely Terminating Polynomial Protocol for Asynchronous Byzantine Agreement with Optimal Resilience", arXiv version of the PODC 2008 paper, [arXiv:0808.1505v1](https://arxiv.org/abs/0808.1505v1) (Section 1, same statements; read in this version).
