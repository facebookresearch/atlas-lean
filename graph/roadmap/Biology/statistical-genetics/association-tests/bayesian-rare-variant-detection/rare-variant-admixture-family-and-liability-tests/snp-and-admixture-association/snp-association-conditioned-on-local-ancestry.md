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

with $Y$ ranging over $\{0, 1\}$. An $AA$ or $EE$ individual contributes both of its alleles to the frequency of its single ancestry, and a heterozygote ($RV$) with local ancestry $AE$, whose phase is not known, is credited with half a reference allele and half a variant allele on each ancestry, that is, with the factor $\bigl[p_{A,Y}(1-p_{A,Y})\,p_{E,Y}(1-p_{E,Y})\bigr]^{1/2}$ rather than the phase sum $p_{A,Y}(1-p_{E,Y}) + (1-p_{A,Y})\,p_{E,Y}$.

The statistic is the likelihood-ratio statistic of $R = 1$ against $R \neq 1$, with $p_A, p_E$ profiled out as nuisance parameters, the suprema taken over $R > 0$ and $p_A, p_E \in [0, 1]$:

$$\chi^2_{\mathrm{SNP1}} = 2 \log \frac{\sup_{R > 0,\ p_A, p_E \in [0, 1]} L(R, p_A, p_E)}{\sup_{p_A, p_E \in [0, 1]} L(1, p_A, p_E)} .$$

## Remarks

The source's claims beyond the statement above. Pasaniuc et al. (2011), Methods, "SNP1: SNP association conditioned on local ancestry": "A χ²(1dof) likelihood ratio test that compares the null hypothesis of case-control odds ratio R = 1 with the alternate hypothesis of R ≠ 1, where R is assumed to be the same across populations, while the allele frequencies are treated as nuisance parameters." Methods, "Optimization algorithm for association statistics for case-control phenotypes": "The number of parameters optimized in the likelihoods is 3 for the SNP1 score, 1 for the ADM score, 3 for the MIX score and 4 for the HET score." "For the SNP1, MIX and HET scores, Brent’s algorithm was used (GSL software library implementation; see Web Resources). The maximization is performed in one dimension over each parameter in turn, repeating for each parameter until the algorithm converges. In rare instances, extreme variation in the slope of the log likelihood as a function of odds ratio can cause the algorithm to not converge; in this situations a simple binary search is used." Results, "Simulations of case-control phenotypes": "The SNP1 score, which is conditioned on local ancestry, is analogous to disease mapping in Europeans or Africans (see Text S1)."

The source writes the statistic with maxima whose parameter ranges it does not name: "Then, the χ² statistic with 1 degree of freedom is:" $\mathrm{SNP1} = 2\bigl(\max_{p_{A,0},\,p_{E,0},\,R} \log L_{AA,AE,EE}(p_{A,0}, p_{E,0}, R) - \max_{p_A,\,p_E} \log L_{AA,AE,EE}(p_A, p_E, 1)\bigr)$ (Methods, "SNP1: SNP association conditioned on local ancestry", p. 10). The ranges in the statement above, $R > 0$ and $p_A, p_E \in [0, 1]$, are those of the formal statement.

## Sources

- B. Pasaniuc, N. Zaitlen, G. Lettre et al., "Enhanced statistical tests for GWAS in admixed populations: assessment using African Americans from CARe and a Breast Cancer Consortium", PLoS Genetics 7 (2011), e1001371, Methods ("SNP1: SNP association conditioned on local ancestry") and Text S1, <https://doi.org/10.1371/journal.pgen.1001371>, PMCID PMC3080860.
