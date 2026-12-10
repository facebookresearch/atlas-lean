# SNP association conditioned on local ancestry

Consider a case–control sample from a two-way admixed population whose ancestral populations are labelled $A$ and $E$. At a candidate biallelic SNP each individual has a local ancestry state $X \in \{AA, AE, EE\}$ giving the number of chromosomes of each ancestry at the locus, and a phenotype $Y \in \{0, 1\}$. Let $p_A, p_E$ be the reference-allele frequencies in controls on chromosomes of ancestry $A$ and $E$, and let $R$ be the allelic odds ratio, assumed equal across ancestries.

Write $RR_{X,Y}, RV_{X,Y}, VV_{X,Y}$ for the numbers of individuals with local ancestry $X$ and phenotype $Y$ that carry $2, 1, 0$ reference alleles, and $p_{a,Y}$ for the reference-allele frequency on chromosomes of ancestry $a \in \{A, E\}$ in phenotype group $Y$: $p_{a,0} = p_a$ in controls and the odds-ratio-tilted frequency

$$p_{a,1} = \frac{R\, p_a}{R\, p_a + (1 - p_a)}$$

in cases. The likelihood is the allele-count likelihood

$$
\begin{aligned}
L(R, p_A, p_E) = {} & \prod_{Y} p_{A,Y}^{2RR_{AA,Y}+RV_{AA,Y}}\,(1-p_{A,Y})^{2VV_{AA,Y}+RV_{AA,Y}} \\
& \cdot \prod_{Y} p_{A,Y}^{RR_{AE,Y}+0.5RV_{AE,Y}}\,(1-p_{A,Y})^{VV_{AE,Y}+0.5RV_{AE,Y}}\; p_{E,Y}^{RR_{AE,Y}+0.5RV_{AE,Y}}\,(1-p_{E,Y})^{VV_{AE,Y}+0.5RV_{AE,Y}} \\
& \cdot \prod_{Y} p_{E,Y}^{2RR_{EE,Y}+RV_{EE,Y}}\,(1-p_{E,Y})^{2VV_{EE,Y}+RV_{EE,Y}},
\end{aligned}
$$

with $Y$ ranging over $\{0, 1\}$. An $AA$ or $EE$ individual contributes both of its alleles to the frequency of its single ancestry, and a heterozygote ($RV$) with local ancestry $AE$, whose phase is not known, is credited with half a reference allele and half a variant allele on each ancestry, that is, with the factor $\bigl[p_{A,Y}(1-p_{A,Y})\,p_{E,Y}(1-p_{E,Y})\bigr]^{1/2}$ rather than the phase sum $p_{A,Y}(1-p_{E,Y}) + (1-p_{A,Y})\,p_{E,Y}$. Conditioning on $X$ means the frequency used for each chromosome is the one of its own ancestry.

The statistic is the likelihood-ratio test of $R = 1$ against $R \neq 1$, with $p_A, p_E$ profiled out as nuisance parameters,

$$\chi^2_{\mathrm{SNP1}} = 2 \log \frac{\sup_{R > 0,\; p_A, p_E \in [0,1]} L(R, p_A, p_E)}{\sup_{p_A, p_E \in [0,1]} L(1, p_A, p_E)} .$$

The suprema are not always attained: if there is at least one case, no case carries a variant allele and the controls do, the likelihood increases with $R$.

## Remarks

The source's claims beyond the statement above. The score is "A χ2(1dof) likelihood ratio test that compares the null hypothesis of case-control odds ratio R = 1 with the alternate hypothesis of R ≠1, where R is assumed to be the same across populations, while the allele frequencies are treated as nuisance parameters" (Methods, "SNP1: SNP association conditioned on local ancestry").

"The number of parameters optimized in the likelihoods is 3 for the SNP1 score […] For the SNP1, MIX and HET scores, Brent's algorithm was used […] The maximization is performed in one dimension over each parameter in turn, repeating for each parameter until the algorithm converges. In rare instances, extreme variation in the slope of the log likelihood as a function of odds ratio can cause the algorithm to not converge; in this situations a simple binary search is used." (Methods, "Optimization algorithm for association statistics for case-control phenotypes")

"The SNP1 score, which is conditioned on local ancestry, is analogous to disease mapping in Europeans or Africans (see Text S1)" (Results, "Simulations of case-control phenotypes"), and "The SNP1 score is analogous to disease mapping in European or African populations, because it is conditioned on local ancestry." (Text S1).

## Expansion

Tilting an allele frequency by an odds ratio, $p \mapsto Rp/(Rp + 1 - p)$, is the retrospective form of a logistic model with per-allele effect $\log R$: it is the case frequency implied by multiplicative penetrance on the allele, and it keeps the frequency in $(0,1)$ for every $R > 0$. Treating $p_A$ and $p_E$ as free is what makes the test robust; the price is two extra nuisance parameters per SNP and the loss of the case-only admixture signal, which lives entirely in the distribution of $X$ that this likelihood conditions on. Simulations on real admixed genotypes put this score at lower power than a trend test corrected only for genome-wide ancestry, because the trend test implicitly uses part of the admixture signal, and lower still than a statistic that models both sources jointly.

## Sources

- B. Pasaniuc, N. Zaitlen, G. Lettre et al., "Enhanced statistical tests for GWAS in admixed populations: assessment using African Americans from CARe and a Breast Cancer Consortium", PLoS Genetics 7 (2011), e1001371, Methods ("SNP1: SNP association conditioned on local ancestry") and Text S1, <https://doi.org/10.1371/journal.pgen.1001371>, PMCID PMC3080860.
