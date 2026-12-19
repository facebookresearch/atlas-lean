# Sign-adjusted incidence matrix

For a matrix `B` with columns indexed by the edges `E` and
phase differences `x`, the matrix $\bar B = B \, \mathrm{diag}(\mathrm{sign}(\sin x_e))$: the
column of $e$ is multiplied by the sign of $\sin x_e$, so it vanishes when $\sin x_e = 0$.

## Sources

- introduced here, for the matrix $\bar B = B \, \mathrm{sign}(D(x))$ of T. Menara, G. Baggio, D. S. Bassett and F. Pasqualetti, "Functional control of oscillator networks", Nature Communications 13 (2022), 4721, Results, "Feasible functional patterns in positive networks", which is stated there for the oriented incidence matrix $B$ of an undirected graph.
