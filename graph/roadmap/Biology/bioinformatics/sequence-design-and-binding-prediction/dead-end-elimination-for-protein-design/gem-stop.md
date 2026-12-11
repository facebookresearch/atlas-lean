# Greedy estimation of minimization: the stopping test (Proposition 2)

With finitely many
rotamers at each position, at least one, let $g$ minimize $E$ and $a^*$ minimize $E^-$ over all
rotamer assignments, let $I_0$ be any real (a guess for $I$), and let $b$ minimize $E$ over the
assignments that survive iMinDEE pruning at $I_0$. If $I_1 = E(b) - E^-(a^*) \le I_0$, then
$I \le I_0$, $g$ survives pruning at $I_0$, and $b$ minimizes $E$ over all assignments.

## Sources

- P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers", PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section "Results", subsection "Greedy estimation of a good approximation for I", Equation (8) and Proposition 2.
