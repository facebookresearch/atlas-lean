# Expansion bound on BDeu scores of SNP patterns

Let a SNP pattern have disease status $X$ ($r$ states) with a parent set of SNPs having $q$ joint genotype instantiations, let $s_{jk}$ be the number of individuals with disease state $k$ in instantiation $j$, and let $\alpha > 0$ be the BDeu prior equivalent sample size. Add further SNPs whose joint genotypes have $v$ combined states, so that the expanded pattern has $qv$ parent instantiations. Then for every way the data split over the new instantiations, the BDeu local score of disease status in the expanded pattern satisfies

$$S_{\mathrm{exp}} \le \prod_{j=1}^q \prod_{k=1}^r \frac{\Gamma\bigl(\alpha/(qv)\bigr)\,\Gamma\bigl(\alpha/(rqv) + s_{jk}\bigr)}{\Gamma\bigl(\alpha/(qv) + s_{jk}\bigr)\,\Gamma\bigl(\alpha/(rqv)\bigr)} .$$

The right side depends only on the current pattern and $v$.

## Remarks

The source's claims beyond the statement above.

- The source states this bound for a disease with two states ($r = 2$), writing $t$ for $v$: for a given SNP pattern with its score from Equation 3, it gives an upper bound for the BDeu score of every SNP pattern formed by adding further SNPs, $t$ being the number of joint states of the added SNPs (Jiang and Neapolitan, section "SNP Patterns and a Bound for SNP Patterns", the sentence before the bound; Eq. (3) and the bound take products over $k = 1, 2$, with hyperparameters $\alpha/(2q)$ and $\alpha/(2qt)$). The source derives the bound from Theorem 1 and prints no proof of it.
- With every variable binary, $t = 2$ when one SNP is added, $t = 4$ when two are added and $t = 8$ when three are (same section, after the bound).
- Merely being able to find such interactions heuristically, often and with no exhaustive search, would already be real progress; the authors' conjecture was that the bound could make this possible, and that conjecture is what the paper investigates (same section).
- In each dataset the SNPs were first ranked by their bound: the bound for adding one SNP when looking for 2-SNP interactions, for adding two SNPs for 3-SNP interactions, and for adding three SNPs for 4-SNP interactions (Methods, "Simulated Data Sets").
- According to the source's tables and figures, the bound usually does far better than chance would predict, and clearly outperforms the score; for a small MAF (0.05) the bound checks on average a fraction of the patterns of about 0.008 at most, against roughly 0.5 expected by chance, and this average fraction generally grows with the MAF (Results, "Simulated Datasets", on Tables 3–5).

## Sources

- X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic interactions from high-dimensional datasets: ameliorating the curse of dimensionality", PLoS ONE 7 (2012), e46771, <https://doi.org/10.1371/journal.pone.0046771>, PMCID PMC3470561. Section "SNP Patterns and a Bound for SNP Patterns": Eq. (3) and the bound that follows it, both for a disease with two states ($r = 2$); the statement above, for any $r$, generalizes that bound. Methods, "Simulated Data Sets", and Results, "Simulated Datasets", for the remarks.
