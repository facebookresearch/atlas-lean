# IBD score for founder events

The [IBD score](../ibd-score.md) measures sharing of segments identical by descent (IBD)
between different members of a group. For $n \ge 2$ diploid individuals, form unordered
pairs of their $2n$ phased haplotypes, excluding pairs from the same individual. For each
pair $p$, let $L_p$ be the sum of the genetic lengths of its shared IBD segments whose
individual lengths lie in the closed window $[\ell_{\min},\ell_{\max}]$. For example,
with a window of $3$ to $20$ centimorgans, two shared segments of lengths $4$ and $18$
contribute $22$ centimorgans: the window applies to each segment, not their sum.

Each pair of individuals contributes four haplotype pairs. The
[number of pairs](../card-between-pairs.md) is therefore the denominator in the score:

$$
\mathrm{IBD}_n = \frac{\sum_p L_p}{\binom{2n}{2}-n}, \qquad
\binom{2n}{2}-n = 2n(n-1) = 4\binom{n}{2}.
$$

Under a probability law for the sample, the score is an average of random lengths:

- [Expected IBD score](../integral-ibd-score.md): if every $L_p$ is integrable with the
  same mean $\lambda$, then $\mathbb{E}[\mathrm{IBD}_n]=\lambda$ for every $n \ge 2$.
- [Exchangeable haplotypes](../integral-ibd-score-of-exchangeable.md): if the joint law of
  the windowed lengths for all haplotype pairs is invariant under every permutation of the
  haplotypes, it suffices that one between-individual pair have integrable length. Its mean
  is then the common mean of all between-individual pairs and the mean of the score.

## Sources

- N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering population-specific disease-associated genes in South Asia", Nature Genetics 49 (2017), main text (IBD score definition) and Online Methods "Phasing, IBD Detection, and IBD Score Algorithm", <https://doi.org/10.1038/ng.3917>, PMCID PMC5675555 (not read; unverified).
