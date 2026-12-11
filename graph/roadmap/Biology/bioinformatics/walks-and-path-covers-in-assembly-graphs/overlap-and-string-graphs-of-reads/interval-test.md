# Interval test of the reduction

`intervalTest Lr c e` holds when the interval
`q^r(lx_c^rev)` of the reversed label of `c` contains that of `e` and `|lx_c| < |lx_e|`, with
intervals taken in the list `Lr` (the suffixes of the reversed reads): the test by which a kept arc
`c` reduces an arc `e` entering the same read.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5, line 10 (`|P| < |Q|` and `q^r(P^r)` contains `q^r(Q^r)`).
