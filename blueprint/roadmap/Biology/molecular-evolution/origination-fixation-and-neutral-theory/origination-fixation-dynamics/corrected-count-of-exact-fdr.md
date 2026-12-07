# Corrected Count of exact FDR

If `fdr` equals the false-call count divided by the candidate count, then multiplying the
candidate count by `1 − fdr` gives the realized true-detection count. With no candidates both
counts are zero, and the ratio in the hypothesis is zero by convention. An FDR estimated from a
validation subset need not satisfy this exactness hypothesis.
