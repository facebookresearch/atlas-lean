# Mutant cell count at a site

`B_i^{n,μ}` at the sample point `ω = (ω.1, ω.2)`: the number
of daughter-choice lists `p` such that the cell `(0, p)` is alive at time `hitTime n ω.1`
(`IsAlive 1 1 0`) and its nucleotide `genome u ω.2 p i` differs from `u i`; it is `0` when there
are infinitely many such `p`.

## Sources

- D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*, arXiv:1905.12355v3 (2020), Section 3.3, equation (3).
