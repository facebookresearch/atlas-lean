# Srikanth–Toueg simulation of authenticated broadcast for n > 3t

For n > 3t, an echo-based broadcast primitive gives synchronous systems without signatures the correctness, unforgeability and relay properties of signed broadcasts, so authenticated algorithms translate into unauthenticated ones; Byzantine agreement follows in 2t + 1 phases. For 3 ≤ n ≤ 3t with t ≥ 1 no such primitive exists.

**Theorem (Srikanth and Toueg, 1987).** Consider $n$ processes in a synchronous system with a completely connected network of reliable links, in which a receiver can identify the immediate sender of each message but there are no signatures, and at most $t$ processes are faulty and behave arbitrarily. A *broadcast primitive* provides operations $\mathrm{broadcast}(p, m, k)$ (process $p$ broadcasts $m$ in round $k$) and $\mathrm{accept}(p, m, k)$ with the properties of signed broadcasts:

1. (correctness) if a correct process $p$ broadcasts $(p, m, k)$ in round $k$, every correct process accepts $(p, m, k)$ in round $k$;
2. (unforgeability) if a correct process $p$ does not broadcast $(p, m, k)$, no correct process ever accepts $(p, m, k)$;
3. (relay) if a correct process accepts $(p, m, k)$ in round $r \ge k$, every other correct process accepts it in round $r + 1$ or earlier.

If $n > 3t$, the source's echo primitive, which implements each round of the simulated algorithm by two phases of message exchange, satisfies properties 1–3 and also (uniqueness) if a correct process accepts $(p, m, k)$, no correct process accepts $(p, m', k)$ with $m' \neq m$; correct processes send $O(n^2)$ messages for each broadcast by a correct process. Replacing signed communication by this primitive in the source's authenticated Byzantine agreement algorithm with a transmitter (its Figure 1), in which all correct processes must agree on a message that is the transmitter's message whenever the transmitter is correct, yields unauthenticated Byzantine agreement for $n > 3t$ in $2t + 2$ phases with $O(n^2 t \log n)$ message bits, and with further optimizations in $2t + 1$ phases with $O(n t^2 \log n)$ bits, counting $O(\log n)$ bits per message (message identifiers, round numbers and process names, with values from a binary domain). The bit counts are for $t \ge 1$ and binary messages; for $t = 0$ a broadcast by a correct process still costs $\Theta(n)$ messages. For $t \ge 1$ and $3 \le n \le 3t$ no broadcast primitive can provide properties 1–3 in this model, since together with the authenticated algorithm it would yield unauthenticated Byzantine agreement with a transmitter among $n$ processes with $t$ faults, which is impossible for $3 \le n \le 3t$. The cases $n \le 2$ are excluded because a primitive exists there: for $n = 1$ a single process accepts exactly its own broadcasts, and for $n = 2$ (with $t \ge 1$) direct delivery suffices, since if the sender is correct every correct receiver accepts its direct message, and if the sender is faulty at most one correct process remains, so relay between distinct correct processes is vacuous. The impossibility is not inferred for $n = 2$ from the three-process reduction. Properties 1–3 are guarantees about acceptance by correct processes; unlike transferable signatures they do not let a process prove to others that a message was signed, and receivers rely only on knowing the immediate sender of each message.

## Expansion

The authenticated algorithm is a variant of Dolev–Strong broadcast: a process extracts a message $m$ when it has accepted $(p, m)$ from $i$ distinct processes, including the transmitter, within rounds $1$ to $i$, broadcasts the first two messages it extracts, and decides on $m$ if it extracted exactly one message. Its proof uses only properties 1–3, so any implementation of those properties gives a correct algorithm. In the echo primitive, $p$ sends $(\mathrm{init}, p, m, k)$ in phase $2k - 1$; a process echoes it on receiving it directly from $p$, or later on receiving $n - 2t$ echoes, and accepts on receiving $n - t$ echoes. Correctness uses that $n - t$ correct processes echo; unforgeability uses that $n - 2t > t$ echoes must include one from a correct process, which by a minimality argument must have received an $\mathrm{init}$ from $p$; relay uses that $n - t$ echoes include $n - 2t$ from correct processes; uniqueness uses $2(n - t) > n + t$.

The phase and bit counts come from two phases per simulated round, at most two broadcasts per correct process, and the reduction to $3t + 1$ active processes; the impossibility for $3 \le n \le 3t$ is a reduction to the classical impossibility of unauthenticated Byzantine agreement with a transmitter, which needs at least three processes.

Key unstated prerequisites needed before this node is ready for formalization:

- The synchronous round model with Byzantine faults, and the authenticated model in which signatures of correct processes cannot be forged.
- The abstract broadcast primitive with properties 1–4 as an interface, so that an authenticated algorithm can be stated against it.
- Dolev–Strong style authenticated broadcast and its correctness proof from properties 1–3 alone.
- Counting lemmas for the thresholds $n - t$ and $n - 2t$ under $n > 3t$.
- The impossibility of unauthenticated Byzantine agreement for $n \le 3t$.

## Depends on

- [Authenticated Byzantine broadcast with unforgeable signatures](authenticated-byzantine-broadcast-with-unforgeable-signatures.md)
- [Dolev–Strong authenticated broadcast](dolev-strong-authenticated-broadcast.md)
- [No synchronous protocol reaches Byzantine agreement when $2 \le n \le 3m$](../not-solves-of-two-le-card.md)

## Proof depends on

- [Authenticated Byzantine broadcast with unforgeable signatures](authenticated-byzantine-broadcast-with-unforgeable-signatures.md)
- [Dolev–Strong authenticated broadcast](dolev-strong-authenticated-broadcast.md)
- [No synchronous protocol reaches Byzantine agreement when $2 \le n \le 3m$](../not-solves-of-two-le-card.md)

## Sources

- T. K. Srikanth and Sam Toueg, "Simulating authenticated broadcasts to derive simple fault-tolerant algorithms", *Distributed Computing* 2(2), 1987, 80–94, [https://doi.org/10.1007/bf01667080](https://doi.org/10.1007/bf01667080) (Sections 2–5).
- T. K. Srikanth and Sam Toueg, "Simulating Authenticated Broadcasts to Derive Simple Fault-Tolerant Algorithms", Cornell University Department of Computer Science Technical Report TR 84-623, July 1984, revised April 1985, the version marked as to appear in *Distributed Computing*, [https://hdl.handle.net/1813/6462](https://hdl.handle.net/1813/6462) (Section 2, properties 1–3; Theorem 1; Theorem 2 for the primitive of Figure 2; Lemma 2; Theorem 3 and Corollaries 1–2 in Section 5; numbering of this version).
