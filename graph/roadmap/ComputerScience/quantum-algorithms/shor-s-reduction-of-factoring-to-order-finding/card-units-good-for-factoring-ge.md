# Lower bound on the units that give a factor in Shor's reduction, as a statement

Let `n` be
an odd positive integer and let `k = n.primeFactors.card` be the number of its distinct prime
factors, with `k - 1` read as `0` when `k = 0` (that is, when `n = 1`). Writing `φ(n)` for the
number of units modulo `n`, at least `(1 - 1 / 2 ^ (k - 1)) * φ(n)` units `x` modulo `n` have even
multiplicative order `r` and satisfy `x ^ (r / 2) ≠ -1`.

## Sources

- P. W. Shor, Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer, SIAM J. Comput. 26(5) (1997), 1484–1509, https://doi.org/10.1137/s0097539795293172, Section 5 (read in arXiv:quant-ph/9508027v2, pp. 15–16).
