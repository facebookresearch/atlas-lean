# Likelihood ratio test for excess synonymous constraint

Let $A$ be a codon alignment of $N$ sequences over an open reading frame together with a
phylogenetic tree $T$. Fit an HKY nucleotide model to $A$ by maximum likelihood to obtain the
transition/transversion ratio $\kappa$, and let $\pi_{x,p}$ be the empirical frequency of base $x$
at codon position $p$ in $A$. Then, with $\kappa$ and $\pi$ fixed, fit by maximum likelihood on the
whole alignment the branch lengths of $T$ and the nonsynonymous-to-synonymous rate ratio $R$ of the
Muse-Gaut (MG94) codon model with F3x4 equilibrium codon frequencies, the alignment-wide synonymous
rate being normalized to $1$. For a window $W$ of consecutive codons, compare two nested models,
which differ only inside $W$ and share all global parameters:

- the null model, in which the synonymous rate in $W$ is held at the alignment-wide value $1$ and
  only a window-specific nonsynonymous rate is fitted;
- the alternative model, which adds one free parameter, a window-specific synonymous rate $s_W > 0$.

Let $\ell_0$ and $\ell_1$ be their maximized log-likelihoods and

$$\Lambda_W = 2\,(\ell_1 - \ell_0).$$

The window is called a synonymous constraint element when $\hat s_W < 1$ and the chi-square
reference $p$-value $P(\chi^2_1 > \Lambda_W)$, the upper-tail probability at $\Lambda_W$ of the
$\chi^2$ distribution with one degree of freedom, falls below a threshold corrected for the number
of windows tested.

## Depends on

- [Codon as a triple of nucleotides](../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/codon.md)
- [Codons differing at exactly one position](../../phylogenetics/substitution-models/codon-substitution-models-and-dn-ds/is-single-change.md)
- [Site likelihood of a phylogenetic tree](../../phylogenetics/likelihood-and-parsimony/felsenstein-s-pruning-algorithm/likelihood.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [HKY85 rate matrix](../../phylogenetics/substitution-models/time-reversible-nucleotide-substitution-models/hky-rate.md)
- [Muse–Gaut codon rate matrix](mg94-rate.md)
- [F3x4 codon frequencies](f3x4-freq.md)

## Remarks

A functional element overlapping a coding region, such as an RNA structure, a splicing signal or a
transcription factor binding site, makes synonymous changes deleterious there, so the local
synonymous rate drops below the genome-wide average while the amino acid sequence is unaffected.
Separating a global fit from a one-parameter local test is what makes the method usable on short,
deeply sampled alignments such as viral genes, where there is not enough data to estimate a full
$61 \times 61$ substitution matrix per window; resolution improves with alignment depth and
total tree length.

The source's claims beyond the statement above. Since the two models are nested and the alternative
has one extra parameter, the source approximates the law of $\Lambda_W$ under the null by the
$\chi^2$ distribution with one degree of freedom (Results, FRESCo subsection; Materials and
methods). It proves no limit theorem for this and checks the approximation by simulation: on
alignments simulated without excess synonymous constraint, the $p$-values are close to uniform
(Results, Figure 2C). Additional file 8 also estimates maximum-likelihood branch lengths for $T$ at
the nucleotide stage; the statement uses those of the codon-model fit, which Materials and methods
and Figure 1B place in the global fit on the full alignment.

## Sources

- R. S. Sealfon, M. F. Lin, I. Jungreis, M. Y. Wolf, M. Kellis, P. C. Sabeti, "FRESCo: finding
  regions of excess synonymous constraint in diverse viruses", Genome Biology 16 (2015) 38,
  <https://doi.org/10.1186/s13059-015-0603-7> (PMC4376164): Results, Figures 1B and 2C,
  Materials and methods, and Additional file 8 (description of the codon model) (not read; unverified).
