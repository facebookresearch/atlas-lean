# GSVD

A normalized GSVD of a real pair is $A=U_1\operatorname{diag}(\sigma_1)V^T$,
$B=U_2\operatorname{diag}(\sigma_2)V^T$, where $U_i$ is `leftᵢ`, $\sigma_i$ is `σᵢ` and $V$ is
`right`. Both $U_i^T U_i=I$ and all weights are positive. The common $V$ is invertible with unit
columns, not necessarily orthogonal. Labels need not be sorted; decreasing generalized ratios
specify one possible order.

## Sources

- P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015), e0121396, Mathematical Method: Tensor GSVD, “Construction”: equation (2) and the normalization, invertibility and positivity conventions stated after equation (3), <https://doi.org/10.1371/journal.pone.0121396>.
- C. F. Van Loan, Generalizing the singular value decomposition, SIAM J. Numer. Anal. 13 (1976), 76–83, <https://doi.org/10.1137/0713009>; C. C. Paige and M. A. Saunders, Towards a generalized singular value decomposition, SIAM J. Numer. Anal. 18 (1981), 398–405, <https://doi.org/10.1137/0718026> (references [7] and [8] among the references [5–13] that the 2015 paper cites for the matrix GSVD).
- O. Alter, P. O. Brown and D. Botstein, Generalized singular value decomposition for comparative analysis of genome-scale expression data sets of two different organisms, Proc. Natl. Acad. Sci. USA 100 (2003), 3351–3356, Mathematical Methods: GSVD, whose genelets are normalized but not necessarily orthogonal (here the columns of $V$) and whose arraylets are orthonormal (here the columns of $U_i$), <https://doi.org/10.1073/pnas.0530258100> (reference [12] of the 2015 paper).
