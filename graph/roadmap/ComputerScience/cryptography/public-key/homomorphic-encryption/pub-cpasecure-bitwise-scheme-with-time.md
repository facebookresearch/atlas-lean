# Bit-by-bit encryption of words is IND-CPA secure

Encrypt each bit
independently under the same public key. Every adversary choosing two words after
seeing that key has a challenge-splicing bit adversary `B` with
`Adv(A) ≤ 2ℓ · Adv(B)` and execution time at most `tA + ℓ * tEnc`.
The reduction samples a uniform coordinate and uses the hybrids replacing successive
prefixes by zeros. Both advantages use `|Pr[win] - 1/2|`.

Execution cost counts only black-box subroutine transitions in
`BitwiseSubroutine` and `bitwiseReductionRun`, with the chosen words cached.
The subroutines must implement the given adversary and encryption functions.
Let `tA` bound the sum of the choosing and guessing transition counts for every key,
adversary coin and ciphertext word, and let `tEnc` bound one encryption for every key, bit
and encryption coin.
Sampling the coordinate and coins, splicing ciphertexts, coordinate bookkeeping,
subroutine input loading, output reading and dispatch are free by convention.

If the bit scheme is IND-CPA secure against `AdmB`, the word scheme is IND-CPA secure against
`AdmA` under the following conditions. The security transfer requires polynomially bounded
word lengths and admissibility of both reductions of every admissible word-adversary family.
`AdmA` and `AdmB` specify the intended efficient implementations; `PubCPASecure` itself does not
supply a probabilistic polynomial-time machine model. Nonempty coin types and a
key- and message-independent explicit-coin representation are assumed. Boneh–Shoup,
Theorem 11.1, gives the direct hybrid between two message sequences. Here the two hybrids pass
through the all-zero word, giving the factor `2ℓ`. The transition-count bound uses the
black-box cost convention above.

## Sources

- C. Gentry, "Fully Homomorphic Encryption Using Ideal Lattices", STOC 2009, pp. 169–178; D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", version 0.6, 2023, Section 11.3.2, Theorem 11.1 and its proof.
