# IBD pseudolikelihood classification of haploid parasite genealogical relationships

For each candidate relationship, use its supplied meiosis-simulation summaries to fit a Beta
component for total IBD, empirical endpoint spikes and an interior KDE for the longest segment
on each chromosome, and add-one-smoothed segment-count categories, including one unseen category.
The score is their product. Classify by any maximizing relationship, retaining all ties, and
compare hypothesis sets by the ratio of their maximum scores.

The interior KDE of the longest-segment component is weighted by the empirical interior
fraction, so that the component integrates to one; Eq. (3) of the source prints `f_kde(x)` on
`(0, 1)`. Simulation generation and the fitting rules are inputs, rather than a claimed fit or
accuracy guarantee. Kernels are nonnegative, integrable, and normalized on `(0,1)` so that the
interior component has its stated mixing mass. Chromosome and simulation counts are positive.
Candidate and hypothesis sets are finite and nonempty; the denominator maximum is positive. The
Beta component uses Mathlib's zero endpoint convention. No independence of the features is
required.

## Sources

- W. Wong et al., "MalKinID: A classification model for identifying malaria parasite genealogical relationships using identity-by-descent", Genetics 229 (2025), iyae197, Methods Eqs. (1)–(5) and Results, https://doi.org/10.1093/genetics/iyae197.
