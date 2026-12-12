# Backward Weight

For a finite-state start/end HMM with transition weights $T$ and emission weights $E$ in a
commutative semiring and letters $x_1, x_2, \dots$, the backward weight $b_L(k, n)$ of a state $n$
at position $k$ for the length $L$ is $T_{n,\mathrm{End}}$ when $k \ge L$, and

$$b_L(k, n) = \sum_{m} T_{n,m}\, E_m(x_{k+1})\, b_L(k+1, m)$$

when $k < L$: it reads $x_{k+1}, \dots, x_L$ and then enters End without reading a letter.
