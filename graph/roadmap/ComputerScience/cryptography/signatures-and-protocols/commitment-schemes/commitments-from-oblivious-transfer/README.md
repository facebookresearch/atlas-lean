# Commitments from Oblivious Transfer and Oblivious PRFs

In a two-message protocol for a keyed function $F$, a receiver with input $x$ and random coins sends one message, a sender holding a key $k$ answers it, and the receiver computes its output from $x$, its coins and the answer. The pages below define the [Diffie–Hellman PRF](diffie-hellman-prf.md), the [blinded-exponentiation protocol](blinded-exponentiation-protocol.md) and [input-private evaluation](input-private-evaluation.md).

**Context.** RFC 9497 asks more of an *oblivious PRF protocol* than correctness and input privacy: the sender should not learn the output either; a receiver running in polynomial time should learn nothing about $k$ beyond one evaluation of $F(k, \cdot)$ per run of the protocol (*key privacy*); and $F$ should be pseudorandom, that is, [PRF-secure](../../../symmetric-key/pseudorandom-functions/prfsecure.md) relative to probabilistic polynomial-time distinguishers, for a family of groups and hash functions indexed by a security parameter. These requirements are recorded here as context only. The pages below do not define key privacy, and they claim neither key privacy nor pseudorandomness for the Diffie–Hellman construction.

- [Diffie–Hellman PRF](diffie-hellman-prf.md)
- [Blinded-exponentiation protocol](blinded-exponentiation-protocol.md)
- [Input-private evaluation of a keyed function](input-private-evaluation.md)
- [The ideal commitment-with-abort functionality](ideal-commitment-functionality.md)
- [Correctness and blinding of the blinded-exponentiation Diffie–Hellman OPRF protocol](diffie-hellman-oprf-blinding.md)
- [Crépeau's commitment from ideal oblivious transfer](commitment-from-oblivious-transfer.md)
- [Crépeau's OT commitment realizes the ideal commitment functionality](ot-commitment-security.md)

## Sources

- A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups", RFC 9497, December 2023, <https://doi.org/10.17487/RFC9497>, Sections 1 and 7.1 (the requirements on an OPRF protocol).
