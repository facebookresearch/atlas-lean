# False-positive rate of a k-of-n variant call rule

At a given time point, $n$ patient-specific single-nucleotide variant assays are run on cell-free DNA. Under the null hypothesis that no tumour DNA is present, model the assays as independent, each called positive with probability $p \in (0,1)$, the per-assay false-positive rate fixed by a confidence threshold calibrated against negative control samples and against samples not expected to carry that variant. The sample is called positive for circulating tumour DNA when at least $k$ assays are positive. Its false-positive rate, the probability that the sample is called positive given that no tumour DNA is present, is the binomial upper tail

$$\mathrm{FPR}(k, n, p) \;=\; \sum_{i=k}^{n} \binom{n}{i} p^{i} (1-p)^{n-i} .$$

Properties, for $p \in (0,1)$: $\mathrm{FPR}(k,n,p)$ is strictly decreasing in $k$ for $1 \le k \le n$, strictly increasing in $n$ for $n \ge k - 1$ with fixed $k \ge 1$, and strictly increasing in $p$ for $1 \le k \le n$.

This is the sample-level rate under the null hypothesis. It is not the probability that an observed positive call is spurious, which also depends on the prevalence of residual disease and on the sensitivity of the assays.

## Proof sketch

Independence across assays is the modelling assumption that makes the tail exact; it is reasonable when the dominant error source is position-specific sequencing and amplification noise, calibrated separately at each locus, rather than a shared contamination event, which would correlate the calls and inflate the true tail above the binomial value.

Monotonicity in $k$ is immediate from dropping nonnegative terms. Monotonicity in $n$ follows from the coupling that adds one further independent assay: the event "at least $k$ positives among the first $n$" implies the same event among $n+1$ assays, and for $n \ge k - 1$ the inclusion is strict with positive probability (since $\mathrm{FPR}(k,n+1,p) - \mathrm{FPR}(k,n,p) = \binom{n}{k-1} p^k (1-p)^{n-k+1} > 0$). This is why the design that was adequate for a panel of about twenty variants required a tightened per-assay threshold when the panel grew to one hundred: the threshold was raised until the expected number of false calls, measured by applying the current threshold to negative samples and extrapolating that rate to the eligible positions of the positive samples, fell below the design target.

The same tail controls sensitivity in the other direction. A rule demanding $k$ positives cannot detect a tumour whose variants are present at allele fractions where fewer than $k$ assays are expected to fire, so raising $k$ to buy specificity costs detection of the lowest-burden samples: with per-assay sensitivity above $99\%$ at variant allele fractions above $0.1\%$, the two-variant rule remains sensitive for samples carrying at least two trackable clonal variants, which is why clonal variants dominate panel design and subclonal clusters are tracked with several variants each.

## Remarks

**The source's claims beyond the statement above.** Abbosh et al. (2017), section "ctDNA profiling in the metastatic setting": "Since 103 variants per time-point were profiled, SNV detection thresholds were increased to maintain platform specificity (see Methods). This resulted in a predicted false positive rate (FPR) of 0.0011 translating to a 10.7% risk of a single false-positive SNV at each time point and a 0.5% risk of 2 false-positive SNVs at each time point when testing 103 SNVs."

## Sources

- C. Abbosh, N. J. Birkbak, G. A. Wilson, M. Jamal-Hanjani, T. Constantin, R. Salari, J. Le Quesne, D. A. Moore, S. Veeriah, R. Rosenthal et al., "Phylogenetic ctDNA analysis depicts early-stage lung cancer evolution", Nature 545 (2017) 446-451, Methods, "Plasma SNV calling algorithm", Extended Data Fig. 1b, and the reported rates for the 103-assay panel, <https://doi.org/10.1038/nature22364> (PMC5812436).
