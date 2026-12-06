# False Positive Rate

The sample-level false-positive rate
`FPR(k, n, p) = ∑_{i=k}^{n} C(n, i) p^i (1-p)^{n-i}` of the rule calling a sample positive
when at least `k` of `n` independent assays are positive, each with per-assay false-positive
rate `p` under the no-tumour-DNA null hypothesis (`upperTail n p k`). This is a panel-level
rate under the null, not the posterior probability that an observed positive call is spurious.

## Sources

- Abbosh et al., Nature 545 (2017), 446–451, Methods, "Plasma SNV calling algorithm", and Extended Data Fig. 1b, <https://doi.org/10.1038/nature22364>.
