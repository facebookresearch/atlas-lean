# Algebraic security margins of arithmetization-oriented ZK hash functions

Determining tight round numbers for ZK-friendly hashes (Poseidon, Rescue-Prime, Anemoi) remains an active frontier because structured round equations can exhibit weighted FreeLunch Gröbner bases, resultant degree drops, and sparse FGLM speedups below semi-regular complexity estimates.

For arithmetization-oriented sponge permutations $\Pi : \mathbb{F}_p^t \to \mathbb{F}_p^t$ deployed inside recursive SNARKs and STARKs, security at $\kappa$ bits requires resisting every known algebraic and statistical attack simultaneously:

1. **Univariate and multivariate interpolation:** Total algebraic degree along arbitrary affine subspaces must prevent Jakobsen–Knudsen interpolation and higher-order differential distinguishers across all $R$ rounds, requiring MDS matrices free of partial-round invariant subspace trails.
2. **Multivariate Gröbner-basis, resultant, and FreeLunch attacks:** The $\mathrm{CICO}_k$ polynomial system must resist not only dense grevlex $F_4/F_5$ under semi-regular estimates, but also weighted-order FreeLunch Gröbner bases, sparse Wiedemann FGLM conversion, Sylvester/Bézout resultant elimination, and fast univariate root finding over $\mathbb{F}_p$.

Because exact solving degrees for structured chained AO ideals over large prime fields $\mathbb{F}_p$ are not governed by generic semi-regularity, establishing tight lower bounds on algebraic attack complexity for Poseidon, Rescue-Prime, Anemoi, and their successors remains an open frontier problem.

## Expansion

Decompose into (i) exact solving-degree lower bounds for non-generic chained round ideals of Poseidon and Anemoi over $\mathbb{F}_p$, (ii) sparse Block-Wiedemann FGLM complexity bounds for FreeLunch quotient algebras of dimension $D = \alpha^N$, (iii) formal analysis of bivariate and multivariate resultant elimination against reduced-round Anemoi and Poseidon, and (iv) rigorous comparison of R1CS/Plonkish constraint cost per bit of proved algebraic security across AO hash families.

## Depends on

- [Algebraic degree growth and invariant subspace trails in Poseidon](algebraic-degree-growth-in-poseidon.md)
- [Rescue and Rescue-Prime alternating forward-inverse permutations](rescue-and-rescue-prime-permutation.md)
- [Anemoi permutation, Flystel S-box, and Jive compression mode](anemoi-flystel-and-jive-construction.md)
- [Gröbner-basis cryptanalysis of arithmetization-oriented CICO systems](groebner-basis-attack-on-ao-cico-systems.md)
- [Free-lunch Gröbner bases and univariate elimination attacks on AO permutations](free-lunch-and-univariate-gcd-attacks-on-ao-hashes.md)
- [Higher-order differential vanishing and Dinur–Shamir cube attacks](higher-order-differential-and-cube-attacks.md)

## Proof depends on

- [Algebraic degree growth and invariant subspace trails in Poseidon](algebraic-degree-growth-in-poseidon.md)
- [Gröbner-basis cryptanalysis of arithmetization-oriented CICO systems](groebner-basis-attack-on-ao-cico-systems.md)
- [Free-lunch Gröbner bases and univariate elimination attacks on AO permutations](free-lunch-and-univariate-gcd-attacks-on-ao-hashes.md)

## Sources

- A. Bariant, A. Boeuf, A. Lemoine, I. Manterola Ayala, M. Øygarden, L. Perrin, and H. Raddum, "The Algebraic FreeLunch: Efficient Gröbner Basis Attacks Against Arithmetization-Oriented Primitives", *CRYPTO 2024*, LNCS 14923, Springer, 2024, Sections 1 and 6 ([DOI 10.1007/978-3-031-68385-5_5](https://doi.org/10.1007/978-3-031-68385-5_5)).
- A. Bariant, C. Bouvier, G. Leurent, and L. Perrin, "Algebraic Attacks against Some Arithmetization-Oriented Primitives", *IACR Transactions on Symmetric Cryptology* 2022(3), 2022, Sections 1 and 6 ([DOI 10.46586/tosc.v2022.i3.73-101](https://doi.org/10.46586/tosc.v2022.i3.73-101)).
- L. Grassi, D. Khovratovich, C. Rechberger, A. Roy, and M. Schofnegger, "Poseidon: A New Hash Function for Zero-Knowledge Proof Systems", *USENIX Security Symposium 2021*, Sections 4–5 ([USENIX Security 2021](https://www.usenix.org/conference/usenixsecurity21/presentation/grassi)).
- C. Bouvier et al., "New Design Techniques for Efficient Arithmetization-Oriented Hash Functions: Anemoi Permutations and Jive Compression Mode", *CRYPTO 2023*, LNCS 14083, Springer, 2023, Sections 6–7 ([DOI 10.1007/978-3-031-38548-3_17](https://doi.org/10.1007/978-3-031-38548-3_17)).
