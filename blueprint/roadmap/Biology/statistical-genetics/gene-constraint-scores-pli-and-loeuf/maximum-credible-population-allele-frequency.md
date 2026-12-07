# Maximum credible population allele frequency for a Mendelian variant

Consider a Mendelian disorder with population prevalence $\pi$ and a candidate variant with penetrance $\phi \in (0, 1]$. Let the **maximum genetic contribution** $G$ be the largest proportion of cases attributable to any single gene, and the **maximum allelic contribution** $A$ the largest proportion of cases (dominant model) or of a gene's pathogenic alleles (recessive model) attributable to any single variant; both are upper bounds taken from case series or variant databases. If a fraction $\phi$ of the carriers of a pathogenic allele of a dominant disorder are affected and the disease of each affected carrier is attributed to it, its carriers have population frequency at most $\pi A/\phi$. The **maximum credible population allele frequency** is

$$q_{\max} = \begin{cases} \dfrac{\pi\, A}{2\,\phi}, & \text{dominant (that carrier frequency divided by the 2 chromosomes of an individual)},\\[2ex] A\,\sqrt{\dfrac{\pi\, G}{\phi}}, & \text{recessive (biallelic cases)}, \end{cases}$$

and, assuming Hardy–Weinberg proportions and that the disease of each affected individual with two pathogenic alleles of the gene is attributed to that gene, a pathogenic allele of a recessive disorder cannot exceed it.

To allow for sampling variance in a reference sample of $AN$ genotyped chromosomes, the **maximum tolerated allele count** is the upper one-sided $95\%$ point of a Poisson law with mean $AN \cdot q_{\max}$: the smallest integer $c$ with

$$\Pr\big(\mathrm{Poisson}(AN \cdot q_{\max}) \le c\big) \ge 0.95 .$$

A variant observed more than $c$ times (in a major continental subpopulation, using that subpopulation's $AN$) is evidence, at nominal one-sided level $5\%$, against a population frequency at most $q_{\max}$; it is not a proof that the variant cannot cause the disorder, since even at frequency $q_{\max}$ the count exceeds $c$ with probability up to $5\%$, and the bound rests on the assumed values of $\pi$, $G$, $A$ and $\phi$. Conversely, a variant's **filtering allele frequency** is the largest population frequency that its observed count still rejects at the $5\%$ level, i.e. the lower one-sided $95\%$ confidence bound on its true frequency; it is disease-independent, and the variant is flagged for a disorder whenever its filtering allele frequency is at least that disorder's $q_{\max}$.

**Example (hypertrophic cardiomyopathy).** With $\pi = 1/500$, $A = 0.02$ (the most common variant explains at most about $2\%$ of cases) and $\phi = 0.5$, $q_{\max} = (1/500)(0.02)/(2 \cdot 0.5) = 4.0 \times 10^{-5}$. With $AN = 121{,}412$ chromosomes the Poisson mean is $4.86$ and the maximum tolerated count is $9$ (it is $5$ for fully penetrant alleles, Poisson mean $2.43$).

## Remarks

Whiffin et al. read the dominant bound as a bound on the allele frequency $q$ of the variant, $q \le q_{\max}$ (Results, "Defining maximum credible population AF": "1/500 × 1/2 (dividing prevalence per individual by the number of chromosomes per individual) × 0.02 × 1/0.5 = 4.0 × 10⁻⁵, which we take as the maximum credible population AF").

Derived, not stated in the source: under Hardy–Weinberg proportions the carriers of an allele of frequency $q$ have frequency $1 - (1 - q)^2 = 2q - q^2$, not $2q$, so the dominant bound reads $1 - (1 - q)^2 \le 2 q_{\max}$. It gives $q \le q_{\max}$ only to first order in $q$, and allows $q > q_{\max}$: if every parent is the heterozygote $(v, w)$, random mating gives $q = 1/2$ and carriers of $v$ of frequency $3/4$; with exactly the carriers affected, $\pi = 3/4$, $A = \phi = 1$ and $q_{\max} = 3/8 < 1/2$.

The [dominant-model frequency](max-credible-afdominant.md), the [recessive-model frequency](max-credible-afrecessive.md), the [maximum tolerated allele count](max-tolerated-count.md) and the [filtering allele frequency](filtering-af.md) have pages of their own.

## Proof sketch

Dominant case: the affected carriers of the variant have population frequency $\phi$ times its carrier frequency; each of them is a case attributed to the variant, and the cases attributable to one variant have population frequency at most $\pi A$, so the carrier frequency is at most $\pi A/\phi$, and $q_{\max}$ is that bound divided by the $2$ chromosomes of an individual. Recessive case: cases due to the gene have frequency at most $\pi G$; under Hardy–Weinberg the probability of carrying two pathogenic alleles of the gene is $q_{\mathrm{gene}}^2$, so $q_{\mathrm{gene}}^2 \phi \le \pi G$, and a single variant accounts for at most a fraction $A$ of the gene's pathogenic alleles, giving $q \le A\sqrt{\pi G/\phi}$. The Poisson step treats the observed allele count as approximately binomial with tiny success probability; an exceedance of the one-sided $95\%$ point is a nominal level-$5\%$ test of the specified frequency, not a categorical exclusion. In the original application to hypertrophic cardiomyopathy, $477$ of $479$ variants reported as pathogenic or likely pathogenic in a published case cohort fell below the threshold (the other two were reclassified on review). Of $601$ ClinVar pathogenic or likely pathogenic variants, $43$ were too common in at least one ExAC population; on curation $42$ of these lacked sufficient evidence of pathogenicity, but one had convincing evidence (observed twice, outside the $95\%$ but within the $99\%$ bound). The post-curation false-positive rates were therefore $0/477$ in the published cohort and $1/559$ in ClinVar, so the filter does not retain every pathogenic variant.

## Depends on

- [Hardy–Weinberg proportions](../../population-genetics/mendelian-foundations-and-mating/hardy-weinberg-law/offspring-apply.md)
- [Maximum credible population allele frequency, dominant model](max-credible-afdominant.md)
- [Maximum credible population allele frequency, recessive model](max-credible-afrecessive.md)
- [Maximum tolerated allele count](max-tolerated-count.md)
- [Filtering allele frequency](filtering-af.md)

## Sources

- N. Whiffin, E. Minikel, R. Walsh et al., "Using high-resolution variant frequencies to empower clinical genome interpretation", Genetics in Medicine 19 (2017), 1151–1158, Materials and Methods ("Defining the statistical framework"), Results ("Defining maximum credible population AF", Tables 1–2) and Supplementary Methods ("The statistical model", "Defining maximum credible AF for recessive diseases" and "Description of the filtering allele frequency"), <https://doi.org/10.1038/gim.2017.26> (PMC5563454).
