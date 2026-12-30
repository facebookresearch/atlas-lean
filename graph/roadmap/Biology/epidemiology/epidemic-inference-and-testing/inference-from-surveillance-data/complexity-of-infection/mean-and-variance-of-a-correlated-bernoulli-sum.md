# Mean and variance of a correlated Bernoulli sum

COIL counts polymorphic calls across a barcode's assays as if the assays were independent. This page gives the first two moments of a count of correlated binary outcomes. The source uses them to judge what happens when assays are in linkage disequilibrium.

**Setting.** $B_1, \dots, B_n$ are Bernoulli random variables with common success probability $p \in (0, 1)$. For $i \ne j$, $\rho_{ij}$ is the correlation between $B_i$ and $B_j$, and $X$ is their sum.

**Lemma.** If $X = \sum_{i=1}^n B_i$ with $B_i \sim \operatorname{Bernoulli}(p)$ and pairwise correlations $\rho_{ij}$, then $\mathbb E X = np$ and

$$\operatorname{Var} X = np(1 - p) + p(1 - p)\sum_{i \ne j}\rho_{ij}.$$

## Remarks

The source's claims beyond the statement above. Linkage disequilibrium between assays overdisperses the polymorphic-call count and makes single-sample COI estimates more extreme while leaving population averages approximately unbiased; relatedness between co-infecting lineages instead makes monomorphic calls more likely and biases COI estimates downward, with no balancing effect (Discussion).

## Sources

- K. Galinsky, C. Valim, A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust, M. L. Baniecki, D. Ndiaye, R. F. Daniels, D. L. Hartl, et al., *COIL: a methodology for evaluating malarial complexity of infection using likelihood from single nucleotide polymorphism data*, Malaria Journal 14 (2015), 4, <https://doi.org/10.1186/1475-2875-14-4>, PMCID PMC4417311. Discussion (expected value and variance of a sum of correlated Bernoulli variables).
