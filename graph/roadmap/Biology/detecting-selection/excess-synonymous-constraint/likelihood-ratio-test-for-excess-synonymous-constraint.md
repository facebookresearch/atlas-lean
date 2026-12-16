# Likelihood ratio test for excess synonymous constraint

Let $A$ be a codon alignment of $N$ sequences over an open reading frame together with a
phylogenetic tree $T$. Fit an HKY nucleotide model by maximum likelihood to obtain $\kappa$, and
estimate base frequencies separately at each codon position from the full alignment. Additional
file 8 also describes an initial maximum-likelihood branch-length estimate at this stage. Next fit
the MG94 codon model to the full alignment to estimate $R$, the nonsynonymous-to-synonymous rate
ratio. Materials and methods describes estimating the branch lengths in this codon-model fit using
the nucleotide-model parameters. The codon model uses F3x4 equilibrium frequencies, and the
alignment-wide synonymous rate is normalised to $1$. For a window $W$ of consecutive codons, compare two nested models, which
differ only inside $W$ and share all global parameters:

- the null model, in which the synonymous rate in $W$ is held at the alignment-wide value $1$ and
  only a window-specific nonsynonymous rate is fitted;
- the alternative model, which adds one free parameter, a window-specific synonymous rate $s_W > 0$.

Let $\ell_0$ and $\ell_1$ be their maximized log-likelihoods and

$$\Lambda_W = 2\,(\ell_1 - \ell_0).$$

The window is called a synonymous constraint element when $\hat s_W < 1$ and the chi-square reference $p$-value
$P(\chi^2_1 > \Lambda_W)$, the upper-tail probability at $\Lambda_W$ of the $\chi^2$ distribution
with one degree of freedom, falls below a threshold corrected for the number of windows tested.

## Depends on

- [Codon as a triple of nucleotides](../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/codon.md)
- [Codons differing at exactly one position](../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)
- [Site likelihood of a phylogenetic tree](../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Remarks

A functional element overlapping a coding region, such as an RNA structure, a splicing signal or a
transcription factor binding site, makes synonymous changes deleterious there, so the local
synonymous rate drops below the genome-wide average while the amino acid sequence is unaffected.
Separating a global fit from a one-parameter local test is what makes the method usable on short,
deeply sampled alignments such as viral genes, where there is not enough data to estimate a full
$61 \times 61$ substitution matrix per window; resolution improves with alignment depth and
total tree length.

The source's claims beyond the statement above. Since the two models are nested and the
alternative has one extra parameter, the source approximates the law of $\Lambda_W$ under the null
by the $\chi^2$ distribution with one degree of freedom (Results, "Finding Regions of Excess
Synonymous Constraint (FRESCo)"; Materials and methods). It proves no limit theorem for this and
checks the approximation by simulation: on alignments simulated without excess synonymous
constraint, the $p$-values are close to uniform (Results, Figure 2C).

## Sources

- R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis, P. C. Sabeti, "FRESCo: finding
  regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015) 38,
  <https://doi.org/10.1186/s13059-015-0603-7> (PMC4376164): Results, Figure 2C, Materials and
  methods, and Additional file 8 (description of the codon model).
