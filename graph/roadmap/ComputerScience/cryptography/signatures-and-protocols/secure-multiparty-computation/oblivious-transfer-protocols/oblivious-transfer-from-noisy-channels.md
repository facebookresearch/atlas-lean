# Oblivious transfer from noisy channels

Crépeau and Kilian showed that any binary symmetric channel with crossover probability strictly between 0 and 1/2 implements oblivious transfer with information-theoretic security, and thus any secure two-party computation.

**Theorem (Crépeau–Kilian, 1988).** Let $\mathrm{BSC}_\varepsilon$ be a binary symmetric channel that flips each transmitted bit independently with probability $\varepsilon$, where $0 < \varepsilon < 1/2$. There is a protocol between a sender and a receiver that uses polynomially many invocations of $\mathrm{BSC}_\varepsilon$ from the sender to the receiver, together with a noiseless two-way public channel, and implements $1$-out-of-$2$ oblivious transfer with statistical security against malicious (unbounded) adversaries, with error probability negligible in the security parameter. Consequently, by the completeness of oblivious transfer, every two-party function can be computed securely given only such a noisy channel.

## Expansion

The parties first build an erasure-like channel from the noisy channel: the sender transmits repetitions of random bits, and the receiver keeps only positions where its received repetitions are unanimous, which identifies reliable and unreliable instances without the sender learning which. Rabin oblivious transfer is obtained from this asymmetry, converted to $1$-out-of-$2$ oblivious transfer by standard reductions, and cheating is controlled with statistical tests and interactive checks that bound the deviation of a malicious party.

Key unstated prerequisites needed before this node is ready for formalization:

- Binary symmetric channels and repetition coding.
- Rabin oblivious transfer and its equivalence with $1$-out-of-$2$ oblivious transfer.
- Statistical security against malicious parties and the completeness of oblivious transfer.

## Depends on

- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)

## Proof depends on

- [Ideal 1-out-of-2, batched and 1-out-of-4 oblivious transfer](oblivious-transfer-functionalities.md)

## Sources

- C. Crépeau and J. Kilian, "Achieving oblivious transfer using weakened security assumptions", Proc. 29th IEEE FOCS (1988), 42–52, [https://doi.org/10.1109/sfcs.1988.21920](https://doi.org/10.1109/sfcs.1988.21920) (main theorem on oblivious transfer from a binary symmetric channel).
