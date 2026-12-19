# Canetti–Rabin asynchronous Byzantine agreement with optimal resilience and polynomial complexity

With private channels, asynchronous Byzantine agreement among n > 3t processes has, for every ε > 0, a protocol polynomial in n and log(1/ε) that never violates agreement or validity and terminates with probability at least 1 − ε, built from asynchronous verifiable secret sharing and a common coin.

**Theorem (Canetti and Rabin, 1993).** Consider $n$ processes in an asynchronous system with private authenticated point-to-point channels between every pair, where messages between honest processes are eventually delivered after finite delays chosen by an adversarial scheduler, and at most $t$ processes are faulty and behave arbitrarily, with $n > 3t$. Binary Byzantine agreement requires agreement (no two honest processes decide differently), validity (if all honest processes start with the same bit $b$, honest processes decide only $b$) and termination (every honest process decides). For every $\varepsilon > 0$ there is a randomized protocol such that:

1. (safety) agreement and validity hold in every execution;
2. (termination) with probability at least $1 - \varepsilon$, every honest process decides;
3. (efficiency) the number of messages and of bits sent by honest processes and their local computation are bounded by a polynomial in $n$ and $\log(1/\varepsilon)$.

The failure probability $\varepsilon$ is a global bound for the whole execution: the protocol is built so that the probabilities of failure of all asynchronous verifiable secret sharing (AVSS) instances it may invoke are bounded in total by $\varepsilon$, rather than each of infinitely many instances failing with a fixed probability. Before this result the only asynchronous protocol with resilience $n > 3t$ needed expected exponential time (Bracha), and the best resilience achieved with polynomial complexity was $n > 4t$ (Feldman and Micali); the result is not almost-surely terminating, which was later achieved by Abraham, Dolev and Halpern.

## Expansion

The protocol follows the round structure of Bracha's protocol but replaces local coins by a common coin, which is built from AVSS: every process shares random secrets, the processes agree on a set of at least $n - t$ completed sharings, and the coin is a function of reconstructed secrets, so that with probability bounded below by a constant all honest processes see the same unpredictable bit. AVSS with $n > 3t$ guarantees, except with a small error probability per instance, that a sharing completed by one honest process is completed by all, that the reconstructed value is fixed at completion time, and that the faulty processes learn nothing about an honest dealer's secret before reconstruction. The error of an instance can be made exponentially small in a security parameter at polynomial cost; choosing that parameter as a function of $\varepsilon$ and of an a priori bound on the number of rounds run before termination with high probability, a union bound over all instances gives the global failure probability $\varepsilon$, while agreement and validity rest only on the deterministic quorum arguments.

Key unstated prerequisites needed before this node is ready for formalization:

- Asynchronous verifiable secret sharing with $n > 3t$ and its completion, binding and secrecy properties with per-instance error.
- Construction of a common coin from AVSS and agreement on a set of completed sharings.
- The round structure of Bracha's protocol driven by a common coin, and the separation of deterministic safety from probabilistic termination.
- A union bound over all AVSS instances, with the security parameter chosen as a function of $\varepsilon$.

## Depends on

None.

## Proof depends on

- [Bracha's local-coin asynchronous Byzantine agreement for n > 3t](bracha-asynchronous-byzantine-agreement.md)
- [Asynchronous binary Byzantine agreement and common coins](../asynchronous-byzantine-agreement-and-dag-protocols/asynchronous-binary-byzantine-agreement.md)
- [Bracha's Byzantine reliable broadcast](../../replication-and-consistency/bracha-s-byzantine-reliable-broadcast.md)

## Sources

- Ran Canetti and Tal Rabin, "Fast asynchronous Byzantine agreement with optimal resilience", *Proceedings of the 25th Annual ACM Symposium on Theory of Computing (STOC 1993)*, 1993, 42–51, [https://doi.org/10.1145/167088.167105](https://doi.org/10.1145/167088.167105) (main result; the prior-work comparison is in the abstract).
- Ittai Abraham, Danny Dolev and Joseph Y. Halpern, "An almost-surely terminating polynomial protocol for asynchronous Byzantine agreement with optimal resilience", *Proceedings of the 27th ACM Symposium on Principles of Distributed Computing (PODC 2008)*, 2008, 405–414, [https://doi.org/10.1145/1400751.1400804](https://doi.org/10.1145/1400751.1400804) (Section 1 and Section 5, describing the Canetti–Rabin protocol as optimally resilient, polynomially efficient and terminating with probability 1 − ε).
- Ittai Abraham, Danny Dolev and Joseph Y. Halpern, "An Almost-Surely Terminating Polynomial Protocol for Asynchronous Byzantine Agreement with Optimal Resilience", arXiv version of the PODC 2008 paper, [arXiv:0808.1505v1](https://arxiv.org/abs/0808.1505v1) (Sections 1 and 5; read in this version).
