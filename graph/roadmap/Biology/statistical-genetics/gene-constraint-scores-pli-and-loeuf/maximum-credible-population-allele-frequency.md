# Maximum credible population allele frequency for a Mendelian variant

Consider a Mendelian disorder and a locus with a finite set of alleles. The population's genotypes follow the [Hardy–Weinberg law](../../population-genetics/hardy-weinberg-law/offspring-apply.md) reached after one generation of random mating from a parental law on ordered pairs of alleles; write $p(a)$ for the frequency of allele $a$ and $H(g)$ for the frequency of the genotype $g$. An individual of genotype $g$ is affected with weight $f(g)$, its penetrance (a probability when $0 \le f(g) \le 1$; any real function is allowed). The [prevalence](../family-based-and-pedigree-methods/risch-recurrence-risk-ratios-for-multilocus-trai/prevalence.md) is $\sum_g H(g) f(g)$, of which the individuals with a genotype in a set $C$ make up $\sum_{g \in C} H(g) f(g)$. Let $\pi$ bound the prevalence, let the **maximum genetic contribution** $G$ be the largest proportion of cases attributable to any single gene, and the **maximum allelic contribution** $A$ the largest proportion of cases (dominant model) or of a gene's pathogenic alleles (recessive model) attributable to any single variant; these are real parameters; the nonnegativity conditions used below are stated explicitly. For a penetrance $\phi$, the **maximum credible population allele frequency** is

$$q_{\max} = \begin{cases} \dfrac{\pi\, A}{2\,\phi}, & \text{dominant},\\[2ex] A\,\sqrt{\dfrac{\pi\, G}{\phi}}, & \text{recessive}. \end{cases}$$

For a reference sample of $n\in\mathbb N$ genotyped chromosomes ($AN$ in the source) and a frequency $q \ge 0$, the **maximum tolerated allele count** $c(n, q)$ is the smallest nonnegative integer $c$ with $\Pr\big(\mathrm{Poisson}(nq) \le c\big) \ge 0.95$. For a nonnegative integer count $k$, the **filtering allele frequency** $F(n, k)$ is the supremum of the frequencies $f \ge 0$ with $c(n, f) < k$, the frequencies whose tolerated count the observed count exceeds; it does not depend on a disorder. The supremum is taken in the reals, with value $0$ for an empty or unbounded set.

**Proposition.**

1. *Dominant model.* Let $v$ be an allele of frequency $q$, with carriers $C_v$ (the genotypes containing $v$). Assume $A \ge 0$, $\phi > 0$, prevalence at most $\pi$, that the carriers make up at most a fraction $A$ of the prevalence (their cases are attributed to $v$), and that their mean penetrance is at least $\phi$: $\phi \sum_{g \in C_v} H(g) \le \sum_{g \in C_v} H(g) f(g)$. Then the carrier frequency $1 - (1-q)^2$ is at most $2 q_{\max}$, and $q \le q_{\max} + 2 q_{\max}^2$.
2. *Recessive model.* Let $S$ be a gene's pathogenic alleles, of total frequency $q_S$, and $v$ an allele with $p(v) \le A\, q_S$. Assume $G \ge 0$, $A \ge 0$, $\phi > 0$, prevalence at most $\pi$, that the genotypes with both alleles in $S$ make up at most a fraction $G$ of the prevalence (their cases are attributed to the gene), and that their mean penetrance is at least $\phi$. Then $p(v) \le A\sqrt{\pi G/\phi}$.
3. *Maximum tolerated count.* $c(n, q)$ exists for every $n$ and $q \ge 0$. For every frequency $0 \le f \le q$, $\Pr\big(\mathrm{Poisson}(nf) > c(n, q)\big) \le 0.05$: rejecting the frequencies at most $q$ when the count exceeds $c(n, q)$ is a test of level $5\%$. If $n > 0$ and $q > 0$, then $\Pr\big(\mathrm{Poisson}(nq) > c(n, q)\big) > 0$.
4. *Filtering allele frequency.* Let $n > 0$. For every count $k$ and frequency $q > 0$, $q \le F(n, k)$ if and only if $c(n, q) < k$: a variant is flagged for a disorder of maximum credible frequency $q$ exactly when its count exceeds that disorder's tolerated count. For $k > 0$, $F(n, k)$ is the largest $f \ge 0$ with $c(n, f) < k$, and $\Pr\big(\mathrm{Poisson}(n F(n, k)) \ge k\big) = 0.05$, so $n F(n, k)$ is Garwood's exact lower $95\%$ limit for a Poisson mean after observing $k$. For every $f \ge 0$, if $K$ has law $\mathrm{Poisson}(nf)$, then $\Pr\big(F(n, K) \le f\big) \ge 0.95$: $F(n, K)$ is a lower one-sided $95\%$ confidence bound for $f$.
5. *Example (hypertrophic cardiomyopathy).* With $\pi = 1/500$, $A = 0.02$ and $\phi = 0.5$, $q_{\max} = 4.0 \times 10^{-5}$, and for $n = 121{,}412$ chromosomes (Poisson mean $4.85648$) the maximum tolerated count is $9$; for fully penetrant alleles, $\phi = 1$, $q_{\max} = 2.0 \times 10^{-5}$ and the count is $5$ (mean $2.42824$).

Divisions by $0$ are read as $0$ and square roots of negative numbers as $0$.

## Remarks

The source's claims beyond the statement above. Results, "Defining maximum credible population AF": "1/500 × 1/2 (dividing prevalence per individual by the number of chromosomes per individual) × 0.02 × 1/0.5 = 4.0 × 10⁻⁵, which we take as the maximum credible population AF".

## Related topics

- [Maximum credible population allele frequency, dominant model](max-credible-afdominant.md): the bound for a disorder of given prevalence, maximum allelic contribution and penetrance.
- [Maximum credible population allele frequency, recessive model](max-credible-afrecessive.md): $q_{\max} = A\sqrt{\pi G/\phi}$.
- [Maximum tolerated allele count](max-tolerated-count.md): the count threshold for a reference sample of $n$ chromosomes and a population allele frequency.
- [Filtering allele frequency](filtering-af.md): of a variant observed $k$ times among $n$ chromosomes.

## Sources

- N. Whiffin, E. Minikel, R. Walsh et al., "Using high-resolution variant frequencies to empower clinical genome interpretation", Genetics in Medicine 19 (2017), 1151–1158, Materials and Methods ("Defining the statistical framework"), Results ("Defining maximum credible population AF", Tables 1–2) and Supplementary Methods ("The statistical model", "Defining maximum credible AF for recessive diseases" and "Description of the filtering allele frequency"), <https://doi.org/10.1038/gim.2017.26> (PMC5563454).
