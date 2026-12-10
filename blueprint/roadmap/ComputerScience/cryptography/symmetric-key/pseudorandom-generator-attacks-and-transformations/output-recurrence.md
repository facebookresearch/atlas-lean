# Linear feedback shift register recurrence

For an $n$-bit state
$(b_{n-1}, \dots, b_0)$ with taps in $\{0, \dots, n-1\}$, each clock outputs the current $b_0$,
computes $b = \sum_{v \in \mathrm{taps}} b_v$ by XOR, and shifts to $(b, b_{n-1}, \dots, b_1)$.
Its output stream $(y_i)$ satisfies $y_{i+n} = \sum_{v \in \mathrm{taps}} y_{i+v}$.
The hypothesis $0 < n$ makes $b_0$ available; no restriction is imposed on the taps or seed.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023; J. L. Massey, “Shift-Register Synthesis and BCH Decoding”, IEEE Transactions on Information Theory 15(1), 1969.
