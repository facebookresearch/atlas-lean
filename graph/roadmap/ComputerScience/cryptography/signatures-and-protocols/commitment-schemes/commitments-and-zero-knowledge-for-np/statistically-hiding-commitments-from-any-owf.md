# Statistically hiding commitments from any one-way function

Haitner, Nguyen, Ong, Reingold and Vadhan constructed statistically hiding commitments from any one-way function, so every NP language has a statistical zero-knowledge argument under the minimal assumption.

**Theorem (Haitner–Nguyen–Ong–Reingold–Vadhan, 2009).** If one-way functions exist, then there is a commitment scheme (for bits, and hence for strings) whose hiding property is statistical, that is, holds against computationally unbounded receivers up to negligible statistical distance, and whose binding property is computational, that is, holds against probabilistic polynomial-time senders. The scheme has a polynomial number of rounds. Consequently every language in $\mathrm{NP}$ has a statistical zero-knowledge argument system, and every language with an interactive proof has a statistical zero-knowledge argument, assuming only one-way functions.

## Expansion

The construction combines the Nguyen–Ong–Vadhan statistically hiding commitments for languages with instance-dependent structure with a transformation from one-way functions to instance-dependent commitments: one-way functions yield, via inaccessible entropy, a protocol in which the sender's accessible entropy is noticeably smaller than its real entropy, and interactive hashing then converts this gap into statistical hiding with computational binding.

Key unstated prerequisites needed before this node is ready for formalization:

- Commitment schemes with statistical hiding and computational binding.
- Interactive hashing and its binding properties.
- Accessible and inaccessible entropy of interactive protocols.

## Depends on

- [Naor's bit commitment from a pseudorandom generator](naor-bit-commitment.md)
- [One-way function families](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)

## Proof depends on

- [Naor's bit commitment from a pseudorandom generator](naor-bit-commitment.md)
- [One-way function families](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)

## Sources

- I. Haitner, M.-H. Nguyen, S. J. Ong, O. Reingold and S. Vadhan, "Statistically Hiding Commitments and Statistical Zero-Knowledge Arguments from Any One-Way Function", SIAM J. Comput. 39(3) (2009), 1153–1218, [https://doi.org/10.1137/080725404](https://doi.org/10.1137/080725404) (main theorem on statistically hiding commitments from one-way functions).
