# Desmet dead-end elimination condition

For tables of internal energies $E(i_r)$ (`E₁`) and
pairwise energies $E(i_r, j_s)$ (`E₂`) of rigid rotamers, with finitely many rotamers at each
position, at least one, rotamers $r$ and $t$ at position $i$ satisfy
$E(i_t) + \sum_{j \ne i} \max_s E(i_t, j_s) < E(i_r) + \sum_{j \ne i} \min_s E(i_r, j_s)$, the
maximum and minimum running over the rotamers $s$ at position $j$.

## Sources

- P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers", PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, section "Results", subsection "Rigid DEE criterion", Equation (2).
