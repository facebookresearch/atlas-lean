# KEM CCA advantage

The bit-guessing advantage `|Pr[kemCcaGame S A = 1] - 1/2|` of the
CCA experiment for key encapsulation.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), the bit-guessing advantage of Section 2.2.5.1 for the 1CCA attack game of Exercise 12.5. That exercise defines the distinguishing advantage `1CCAadv[A, Ekem] = |Pr[W₀] - Pr[W₁]|`, which is twice the bit-guessing one by equation (2.11).
