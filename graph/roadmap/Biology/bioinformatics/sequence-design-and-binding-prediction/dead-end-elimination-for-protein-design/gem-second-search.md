# Greedy estimation of minimization: the second search (Proposition 2)

With finitely many
rotamers at each position, at least one, let $g$ minimize $E$ and $a^*$ minimize $E^-$ over all
rotamer assignments, and let $b$ be any assignment, such as the best one found by a first search,
with $I_1 = E(b) - E^-(a^*)$. Then $I \le I_1$, some assignment surviving iMinDEE pruning at
$I_1$ minimizes $E$ over the surviving assignments, and every such assignment minimizes $E$ over
all assignments.

## Sources

- P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers", PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section "Results", subsection "Greedy estimation of a good approximation for I", Equation (8) and Proposition 2.
