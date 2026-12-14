# Kiayias–Russell–David–Oliynykov: common prefix, chain growth and chain quality of static-stake Ouroboros

In the synchronous slot model with stake-weighted slot leaders and an adversary holding a $(1 - \epsilon)/2$ fraction of the stake, the static-stake Ouroboros proof-of-stake protocol keeps common prefix, chain growth and chain quality throughout an epoch, except with probability exponentially small in the parameters.

**Theorem (Kiayias, Russell, David and Oliynykov, 2017).** Consider the static-stake protocol $\pi_{\mathrm{SPoS}}$ run by stakeholders $U_1, \dots, U_n$ whose public keys and stakes $s_1, \dots, s_n$ are fixed in the genesis block. Time is divided into slots; in each slot, an ideal diffusion functionality lets every party broadcast once and, by the end of the slot, delivers all messages diffused in it, while the adversary may read all messages and choose their delivery order within the slot. An ideal functionality supplies randomness that selects, independently for each slot of an epoch of $R$ slots, a slot leader $U_i$ with probability $s_i/\sum_k s_k$, and only the slot leader may issue a block for that slot, signed with its key; signatures are idealized by a signature functionality, which existentially unforgeable signature schemes realize. Honest stakeholders extend the longest valid chain they know. The adversary corrupts stakeholders whose stakes sum to the *adversarial stake ratio*; the corruptions effective for the epoch are fixed in advance, akin to static corruption. The analysis is in the standard model, without a random oracle. The total stake $\sum_k s_k$ is positive, the guarantees are for a single epoch of $R \ge 1$ slots in this idealized model, and the independence of slot leaders across slots rests on the static stake distribution fixed in the genesis block and the ideal randomness functionality. Then, for constants $\epsilon \in (0, 1)$, $\alpha$ with $\epsilon < \alpha < 1/2$, and positive integers $k, R, s, \ell$:

- (common prefix) if the adversarial stake ratio is at most $(1 - \epsilon)/2$, the probability that $\pi_{\mathrm{SPoS}}$ violates the common prefix property with parameter $k$ (the chains of two honest parties at slots $sl_1 < sl_2$ satisfy that the first, with its last $k$ blocks removed, is a prefix of the second) during an epoch of $R$ slots is at most $\exp(-\Omega(\sqrt k) + \ln R)$, the constant in $\Omega$ depending only on $\epsilon$;
- (chain growth) against an adversary with stake ratio at most $\alpha - \epsilon$, the chains of honest parties at slots at least $s$ apart differ in length by at least $(1 - \alpha)s$ throughout the epoch, with probability at least $1 - \exp(-\Omega(\epsilon^2 s) + \ln R)$;
- (chain quality) against an adversary with stake ratio at most $\alpha - \epsilon$, in every $\ell$ consecutive blocks of the chain of an honest party the fraction of adversarial blocks is at most $\alpha/(1 - \alpha)$ throughout the epoch, with probability at least $1 - \exp(-\Omega(\epsilon^2 \alpha \ell) + \ln R)$.

## Expansion

The common prefix proof abstracts an execution by its *characteristic string* $w \in \{0, 1\}^R$, with $w_i = 1$ when slot $i$ has an adversarial leader, and the possible chains by a *fork* over $w$, a tree of tines labeled by slots. A common prefix violation with parameter $k$ yields a *forkable* substring of $w$ of length at least $k$, one admitting a fork with two disjoint tines of maximal length. When each $w_i$ is independently $1$ with probability $(1 - \epsilon)/2$, a combinatorial analysis of closed forks through the *reach* and *margin* of a fork, which evolve as a Markov chain along $w$, shows that a string of length $m$ is forkable with probability $2^{-\Omega(\sqrt m)}$, and a union bound over the substrings of the characteristic string of the epoch gives the bound. Chain growth and chain quality follow from Chernoff bounds on the number of honest and adversarial slots in a window, since each honest slot extends every honest chain by a block.

Key unstated prerequisites needed before this node is ready for formalization:

- The execution model with an environment, the diffusion, key and leader-selection functionalities, and the signature functionality with its realization by unforgeable signatures.
- Characteristic strings, forks, tines, divergence and forkable strings, with the reduction from common prefix violations to forkable substrings.
- The reach and margin recurrences for closed forks and the resulting bound on the probability that a random string is forkable.
- Chernoff and union bounds over the slots of an epoch.

## Depends on

- [Garay–Kiayias–Leonardos: common prefix and chain quality of the Bitcoin backbone](garay-kiayias-leonardos-bitcoin-backbone.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Proof depends on

- [Garay–Kiayias–Leonardos: common prefix and chain quality of the Bitcoin backbone](garay-kiayias-leonardos-bitcoin-backbone.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Sources

- Aggelos Kiayias, Alexander Russell, Bernardo David and Roman Oliynykov, "Ouroboros: a provably secure proof-of-stake blockchain protocol", *Advances in Cryptology – CRYPTO 2017*, Lecture Notes in Computer Science, Springer, 2017, 357–388, [https://doi.org/10.1007/978-3-319-63688-7_12](https://doi.org/10.1007/978-3-319-63688-7_12) (the common prefix, chain growth and chain quality theorems for the static-stake protocol).
- Aggelos Kiayias, Alexander Russell, Bernardo David and Roman Oliynykov, "Ouroboros: a provably secure proof-of-stake blockchain protocol", Cryptology ePrint Archive, Report 2016/889, version dated 23 June 2017, [https://eprint.iacr.org/2016/889](https://eprint.iacr.org/2016/889) (Section 2 for the model and the properties; Section 4 for the static-stake protocol, Definition 4.6, Definitions 4.9 to 4.17, Theorem 4.13 on forkable strings, Theorem 4.26, Theorem 4.27 for common prefix, Theorem 4.31 for chain growth and Theorem 4.32 for chain quality; later versions of the report are revised).
