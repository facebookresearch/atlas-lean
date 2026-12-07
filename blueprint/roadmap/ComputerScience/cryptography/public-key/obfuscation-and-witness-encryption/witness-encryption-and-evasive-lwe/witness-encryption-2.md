# Witness encryption for an NP language

The first wanted set consists exactly of
polynomial-time encryption and decryption algorithms with perfect correctness for
the witness relation `R` and fixed-statement soundness. For every PPT adversary there
is one negligible `ν` such that, for every `x ∉ L` and every security parameter `λ`,
the absolute difference between its acceptance probabilities on encryptions of the
bits `0` and `1` is strictly below `ν λ`. The adversary does not choose `x`.

The relation is polynomial-time, polynomially balanced, and recognizes precisely `L`. The statement
is the public key and any accepting witness is a decryption key. The second set is the subclass
satisfying `SubexponentiallySecure`, which gives the refinement with size `2^(λ^c)` and error
`2^(-λ^c)` for some `c > 0`, in the bounded-fan-in circuit model. The public statement is supplied
to distinguishers, equivalently included in their public ciphertext view. Padding is only the input
convention for circuits.

## Sources

- S. Garg, C. Gentry, A. Sahai and B. Waters, "Witness Encryption and its Applications", STOC 2013, IACR ePrint 2013/258, Definition 3.1; Y. Huang, R. Ilango and H. Ren, "NP-Hardness of Approximating Meta-Complexity: A Cryptographic Approach", STOC 2023, ECCC TR23-046, Definition 2.1.
