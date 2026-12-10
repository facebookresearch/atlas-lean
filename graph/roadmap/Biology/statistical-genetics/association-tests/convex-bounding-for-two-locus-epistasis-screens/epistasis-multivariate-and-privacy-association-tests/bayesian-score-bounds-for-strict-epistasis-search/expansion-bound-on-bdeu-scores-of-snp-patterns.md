# Expansion bound on BDeu scores of SNP patterns

Let a SNP pattern have disease status $X$ ($r$ states) with a parent set of SNPs having $q$ joint genotype instantiations, let $s_{jk}$ be the number of individuals with disease state $k$ in instantiation $j$, and let $\alpha > 0$ be the BDeu prior equivalent sample size. Add further SNPs whose joint genotypes have $v$ combined states, so that the expanded pattern has $qv$ parent instantiations. Then for every way the data split over the new instantiations, the BDeu local score of disease status in the expanded pattern satisfies

$$S_{\mathrm{exp}} \le \prod_{j=1}^q \prod_{k=1}^r \frac{\Gamma\bigl(\alpha/(qv)\bigr)\,\Gamma\bigl(\alpha/(rqv) + s_{jk}\bigr)}{\Gamma\bigl(\alpha/(qv) + s_{jk}\bigr)\,\Gamma\bigl(\alpha/(rqv)\bigr)} .$$

The right side depends only on the current pattern and $v$.

## Remarks

The source's claims beyond the statement above.

- The source states this bound for a disease with two states ($r = 2$), writing $t$ for $v$: "Given a SNP pattern and the score in Equation 3, an upper limit on the BDeu score of any SNP pattern obtained by adding more SNPs is as follows (t is the number of combined states of the SNPs added):" (Jiang and Neapolitan, section "SNP Patterns and a Bound for SNP Patterns", the sentence before the bound; Eq. (3) and the bound take products over $k = 1, 2$, with hyperparameters $\alpha/(2q)$ and $\alpha/(2qt)$). The source obtains the bound "Using Theorem 1" and prints no proof of it.
- "If all variables are binary, and we are looking only for a bound on adding one SNP, $t = 2$, if it is a bound on adding two SNPs, $t = 4$, and if it is a bound on adding three SNPs, $t = 8$." (same section, after the bound)
- "We would achieve valuable progress if we could just often heuristically locate such interactions without an exhaustive search. We conjectured that the bound might enable us to do that, and that is what is investigated here." (same section)
- "For each of the datasets, we first sorted the SNPs by their bounds. For the 2-SNP interactions, it was the bound on adding one SNP; for the 3-SNP interactions, it was the bound on adding two SNPs; and for the 4-SNP interactions, it was the bound on adding three SNPs." (Methods, "Simulated Data Sets")
- "These tables and figures show that the bound usually performs much better than we would expect by chance, and also performs substantially better than the score. When the MAF is small (0.05) the average fraction of patterns checked by the bound is at most around 0.008. By chance alone we would expect that average to be around 0.5. In general, the average fraction increases as the MAF increases." (Results, "Simulated Datasets", on Tables 3–5)

## Sources

- X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic interactions from high-dimensional datasets: ameliorating the curse of dimensionality", PLoS ONE 7 (2012), e46771, <https://doi.org/10.1371/journal.pone.0046771>, PMCID PMC3470561. Section "SNP Patterns and a Bound for SNP Patterns": Eq. (3) and the bound that follows it, both for a disease with two states ($r = 2$); the statement above, for any $r$, generalizes that bound. Methods, "Simulated Data Sets", and Results, "Simulated Datasets", for the remarks.
