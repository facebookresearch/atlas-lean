# Disruption-preserving permutation null for co-occurrence of copy-number events

For two markers on different chromosomes and two event kinds, the disruption-preserving permutation null is the law of the number of samples that carry both events after an annealed run of within-lineage chromosome swaps. Each swap is accepted with a probability that penalizes changes in the per-sample amplification and deletion burdens.

**Data.** A cohort has a finite set of samples $j$, each with a lineage and a sub-lineage, and a finite set of markers, each on a chromosome. The observed table $x$ gives, for every sample and marker, an [event call](../../event.md): amplification, deletion, or none. An [assignment](../../assignment.md) $\sigma$ chooses, for each chromosome $c$, a permutation $\sigma_c$ of the samples that maps every sample to a sample of the same lineage. The [reassigned table](../../reassign.md) gives sample $j$ at marker $m$ the call $x(\sigma_{c(m)}(j), m)$, where $c(m)$ is the chromosome of $m$. It moves whole chromosome profiles between samples and keeps the markers fixed, so it [preserves each marker's event counts within each lineage](../../marginal-reassign.md).

**Mismatch.** Let $A_j$ and $D_j$ be the numbers of amplified and deleted markers of sample $j$ in the observed table ([burdens](../../burden.md)), and $A'_j, D'_j$ those of a proposed table. For temperature factors $T = (T_{\mathrm{amp}}, T_{\mathrm{del}})$ with $T_{\mathrm{amp}}, T_{\mathrm{del}} > 0$ ([temperatures](../../temperatures.md)), the [mismatch](../../mismatch.md) of the proposed table is

$$E_{\mathrm{tot}} = T_{\mathrm{amp}} \sum_{j} \frac{A'_j - A_j}{A_j + 1} \;+\; T_{\mathrm{del}} \sum_{j} \frac{D'_j - D_j}{D_j + 1},$$

with signed differences ([burden change](../../burden-change.md)). The reference burdens are always those of the observed table, and the additive $1$ in each denominator keeps the terms finite for samples with no events.

**Run.** The run starts from the [initial law](../../initial-law.md): each chromosome's permutation is drawn independently and uniformly among the permutations that preserve (lineage, sub-lineage). It then runs through a finite list of temperatures, nondecreasing in each component. At each step it draws a uniform chromosome $c$ and an independent uniform ordered pair $(a, b)$ of distinct samples of the same lineage ([sample pairs](../../sample-pair.md), [uniform draws](../../uniform-draw.md)). It proposes [swapping](../../swap-on.md) the labels $a$ and $b$ on chromosome $c$, and accepts the proposal with probability $\max(0, \min(1, 1 - E_{\mathrm{tot}}))$ ([acceptance probability](../../acceptance-probability.md)), where $E_{\mathrm{tot}}$ is the mismatch of the proposed reassigned table; otherwise it keeps the current assignment ([swap step](../../swap-step.md)). If there is no chromosome or no eligible pair, the step leaves the assignment unchanged. This gives the [law of the assignment](../../assignment-law.md) after the schedule.

**The null.** For markers $m, n$ on distinct chromosomes and event kinds $k, q$, the *disruption-preserving permutation null* is the law, under the assignment law after the schedule, of the number of samples whose reassigned table has call $k$ at $m$ and call $q$ at $n$ ([co-occurrences](../../cooccurrences.md)).

## Remarks

The burdens enter only through the acceptance probability, which equals $1 - E_{\mathrm{tot}}$ whenever that number lies in $[0, 1]$; the null does not condition on the burdens matching exactly. The [mismatch is zero when the proposed burdens equal the observed ones](../../mismatch-of-burden-eq.md). With a single sub-lineage the initial permutations are uniform within lineages.

## Expansion

The functional is a weighted $\ell^1$-type discrepancy between the current and the observed burden vectors, normalized per sample so that a deviation of a few markers counts heavily in a quiet genome and lightly in a disrupted one; raising $T_{\mathrm{amp}}$ and $T_{\mathrm{del}}$ over the run sharpens the acceptance rule toward configurations that match the observed burdens, the usual annealing schedule read in the direction of increasing stringency. The need for the construction is visible in what it changes: with only the unconstrained permutation, pairs of recurrent events appear positively correlated across a cohort merely because samples differ in overall genomic disruption, and correlations, not anticorrelations, are the ones inflated. Under the burden-preserving null the surviving signal in the analysis that motivated it was an excess of anticorrelations, which overlapped significantly with protein–protein interaction edges, whereas the correlated pairs showed no such overlap.

## Sources

- T. I. Zack, S. E. Schumacher, S. L. Carter et al., "Pan-cancer patterns of somatic copy number alteration", Nature Genetics 45 (2013), 1134–1140, Methods section 7 ("Correlation analysis", displayed equation for $E_{\mathrm{tot}}$), <https://doi.org/10.1038/ng.2760>, PMCID PMC3966983.
