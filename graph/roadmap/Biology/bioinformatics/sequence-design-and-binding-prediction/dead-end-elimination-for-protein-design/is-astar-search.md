# A\* search over the surviving assignments

**A\* search over the surviving assignments.** With finitely many rotamers at each position,
at least one, the list `l` enumerates exactly the assignments surviving iMinDEE pruning at the
real $I'$, in nondecreasing order of $E^-$; the search minimizes its first `k` entries, and `b`
is one of them of least minimized energy $E$; and either `k` is the length of `l` or the lower
bound $E^-$ of the next entry is at least $E(b)$, where the search stops.

## Sources

- P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers", PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section "Results", subsections "MinDEE/A*" and "Greedy estimation of a good approximation for I".
