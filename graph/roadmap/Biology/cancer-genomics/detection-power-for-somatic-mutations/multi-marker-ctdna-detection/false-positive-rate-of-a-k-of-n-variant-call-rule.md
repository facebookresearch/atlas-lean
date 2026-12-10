# False-positive rate of a k-of-n variant call rule

At a given time point, $n$ patient-specific single-nucleotide variant assays are run on cell-free DNA. Under the null hypothesis that no tumour DNA is present, model the assays as independent, each called positive with probability $p \in (0,1)$, the per-assay false-positive rate fixed by a confidence threshold calibrated against negative control samples and against samples not expected to carry that variant. The sample is called positive for circulating tumour DNA when at least $k$ assays are positive. Its false-positive rate, the probability that the sample is called positive given that no tumour DNA is present, is the binomial upper tail

$$\mathrm{FPR}(k, n, p) \;=\; \sum_{i=k}^{n} \binom{n}{i} p^{i} (1-p)^{n-i} .$$

Properties, for $p \in (0,1)$: $\mathrm{FPR}(k,n,p)$ is strictly decreasing in $k$ for $1 \le k \le n$, strictly increasing in $n$ for $n \ge k - 1$ with fixed $k \ge 1$, and strictly increasing in $p$ for $1 \le k \le n$.

This is the sample-level rate under the null hypothesis. It is not the probability that an observed positive call is spurious, which also depends on the prevalence of residual disease and on the sensitivity of the assays.

## Proof sketch

Independence across assays is the modelling assumption that makes the tail exact; it is reasonable when the dominant error source is position-specific sequencing and amplification noise, calibrated separately at each locus, rather than a shared contamination event, which can correlate the calls and change the tail in either direction.

Monotonicity in $k$ is immediate from dropping nonnegative terms. Monotonicity in $n$ follows from the coupling that adds one further independent assay: the event "at least $k$ positives among the first $n$" implies the same event among $n+1$ assays, and for $n \ge k - 1$ the inclusion is strict with positive probability (since $\mathrm{FPR}(k,n+1,p) - \mathrm{FPR}(k,n,p) = \binom{n}{k-1} p^k (1-p)^{n-k+1} > 0$). This is why the design that was adequate for a panel of about twenty variants required a tightened per-assay threshold when the panel grew to one hundred: the threshold was raised until the expected number of false calls, measured by applying the current threshold to negative samples and extrapolating that rate to the eligible positions of the positive samples, fell below the design target.

If under the alternative the calls are independent with common success probability $q$, the detection probability is the binomial upper tail with parameter $q$. Raising $k$ cannot increase it. A mean below $k$ does not make detection impossible.

## Remarks

**The source's claims beyond the statement above.** For a panel of $103$ variants per time point, Abbosh et al. (2017), section "ctDNA profiling in the metastatic setting", raise the detection thresholds and report a predicted false-positive rate of $0.0011$ per variant, which they convert into a $10.7\%$ risk of one false-positive variant and a $0.5\%$ risk of two at each time point.

## Sources

- C. Abbosh, N. J. Birkbak, G. A. Wilson, M. Jamal-Hanjani, T. Constantin, R. Salari, J. Le Quesne, D. A. Moore, S. Veeriah, R. Rosenthal et al., "Phylogenetic ctDNA analysis depicts early-stage lung cancer evolution", Nature 545 (2017) 446-451, Methods, "Plasma SNV calling algorithm", Extended Data Fig. 1b, and the reported rates for the 103-assay panel, <https://doi.org/10.1038/nature22364> (PMC5812436).
