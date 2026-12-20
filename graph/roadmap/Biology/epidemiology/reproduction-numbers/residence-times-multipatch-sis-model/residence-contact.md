# Contact matrix for the residence-times SIS model

For finitely many patches, write
$P_{ij}$ for the fraction of time group $i$ spends at destination $j$, $N_i$ for its size and
$β_j$ for the risk at $j$. With effective populations $M=P^T N$, the matrix is
$C=P\,\mathrm{diag}(β_j/M_j)P^T$. The formula accepts real inputs and uses zero for division by
zero; a destination visited by a positive population has $M_j>0$ for nonnegative inputs.

## Sources

- D. Bichara et al., arXiv:1503.08881 (2015), Section 2 (not read; unverified).
