# Range avoidance and its circuit-class restrictions are total on valid instances

Given an encoded Boolean circuit with `n < m`, whose every output bit is computed by a
circuit in `𝒞`, `𝒞`-Avoid has an `m`-bit answer different from every circuit output.
The image has at most `2^n` elements, while the output space has `2^m` elements.
Taking `𝒞 n m = Set.univ` gives Avoid; taking `𝒞 = nc0Class ι k` for fixed `k` gives
`NC⁰_k`-Avoid.

The gate basis and its Boolean interpretation are parameters, as is a bitstring encoding
of circuits. Nullary constant gates are permitted, and no positive-input assumption is made.
The minimal-stretch case `m = n + 1` is included; the sources identify it as the hardest case.

## Sources

- R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, "Total Functions in the Polynomial Hierarchy", ITCS 2021, LIPIcs 185, Section 2 (the problem Empty); O. Korten, "The Hardest Explicit Construction", FOCS 2021, arXiv:2106.00875, Definition 3; H. Ren, R. Santhanam and Z. Wang, "On the Range Avoidance Problem for Circuits", FOCS 2022, ECCC TR22-048, Problem 1.1, Section 1.1 (Question 1.3) and Section 1.3.3.
