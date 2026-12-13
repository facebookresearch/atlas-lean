# Linear feedback shift register

For a positive integer $n$, an $n$-bit *linear feedback shift register* (LFSR) with tap set $T \subseteq \{0, \dots, n-1\}$ has state $(b_{n-1}, \dots, b_0) \in \{0,1\}^n$. Each clock cycle it outputs $b_0$, computes the feedback bit $b = \bigoplus_{v \in T} b_v$, and moves to the state $(b, b_{n-1}, \dots, b_1)$. For any taps and seed, its output sequence satisfies, at every natural index $i$, the linear recurrence $y_{i+n} = \bigoplus_{v \in T} y_{i+v}$.

## Related topics

- [Generator of a linear feedback shift register](generator.md): the LFSR as a generator, mapping the seed to the first $\ell$ output bits.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
- J. L. Massey, "Shift-Register Synthesis and BCH Decoding", IEEE Transactions on Information Theory 15(1), 1969.
