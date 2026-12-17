# Changing one rotamer changes only the terms at its position

For every assignment $a$,
position $i$ and rotamer $t$ at $i$, let $a'$ be $a$ with $a_i$ replaced by $t$. Then
$E^-(a') - E^-(a) = \bigl[E^-(i_t) + \sum_{j \ne i} E^-(i_t, j_{a_j})\bigr] -
\bigl[E^-(i_{a_i}) + \sum_{j \ne i} E^-(i_{a_i}, j_{a_j})\bigr]$.

## Sources

- P. Gainza, K. E. Roberts and B. R. Donald, "Protein design using continuous rotamers", PLoS Computational Biology 8 (2012), e1002335, doi:10.1371/journal.pcbi.1002335, Supporting Information, Text S1 (proof of Proposition 1).
