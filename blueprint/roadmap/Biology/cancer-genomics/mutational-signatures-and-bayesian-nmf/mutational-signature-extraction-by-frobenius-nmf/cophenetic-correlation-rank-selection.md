# Well-definedness of cophenetic-correlation rank selection

For a nonempty finite
sample set and a positive number of realized NMF runs at each candidate
rank `k.val + 1`, choose a maximal-exposure component for every sample, with ties resolved
by the supplied fixed assignment. The consensus entries lie in `[0,1]`. A completed
average-linkage run on the entrywise dissimilarity `1 - consensus` supplies cophenetic
distances. Their Pearson correlation with the dissimilarities uses only pairs `m < m'`,
is defined exactly when both pair vectors are nonconstant, and lies in `[-1,1]`.
At rank one, or whenever every run assigns all samples to one component, consensus is
entrywise one, dissimilarities and cophenetic distances are zero, and correlation is undefined.
The reconstruction error, the mean of the per-run Frobenius errors, is nonnegative.
If any ranks satisfy
the retention criteria, a largest retained rank can be selected.

The statement conditions on the outputs of runs from random initializations, requiring
entrywise nonnegativity of the signature and exposure matrices. It prescribes neither a
solver nor a probability law. No ultrametric assumption is imposed on the consensus
dissimilarity. The finite candidate range and the consecutive-prefix interpretation in
`Retained` are formalization choices; `high` and `steep` are parameters because the sources
prescribe no numerical thresholds.

## Sources

- S. Nik-Zainal, L. B. Alexandrov, D. C. Wedge et al., *Mutational processes molding the genomes of 21 breast cancers*, Cell 149 (2012), 979–993, Extended Experimental Procedures and Figure S2, https://doi.org/10.1016/j.cell.2012.04.024; J. P. Brunet, P. Tamayo, T. R. Golub and J. P. Mesirov, *Metagenes and molecular pattern discovery using matrix factorization*, PNAS 101 (2004), 4164–4169, https://doi.org/10.1073/pnas.0308531101.
