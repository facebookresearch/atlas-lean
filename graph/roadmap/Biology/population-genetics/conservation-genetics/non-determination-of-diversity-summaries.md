# Heterozygosity, allelic richness and rare-allele retention are distinct summaries

Consider frequency vectors on $\{1,2,3\}$ with nonnegative real entries
summing to one. Use the [three summaries](diversity-comparisons-with-600-gene-copies.md)
$H$ (heterozygosity), $A$ (allelic richness) and $R$ (retention of allele
$1$, initially rare at the reference frequencies $(1/100,99/200,99/200)$).

None of these scalar summaries determines either of the others. For every
ordered pair of distinct summaries $F,G$ from $H,A,R$, there are frequency
vectors $p,q$ with $F(p)=F(q)$ and $G(p)\ne G(q)$.

The comparison assumes no dynamics connecting the snapshots. Sample
richness, sample heterozygosity and stochastic loss times require separate
models. Neither these comparisons nor geometric decay of mean heterozygosity
establishes that rare alleles are lost faster. Such a comparison requires
initial states, a loss-time statistic and a rule for comparing it.

## Depends on

- [Four diversity comparisons with 600 gene copies](diversity-comparisons-with-600-gene-copies.md) for the definitions of $H$, $A$ and $R$ and the reference frequencies.

## Proof depends on

- [Four diversity comparisons with 600 gene copies](diversity-comparisons-with-600-gene-copies.md) for the pairs of frequency vectors.
- [When one summary determines another](when-one-summary-determines-another.md) for the criterion comparing two inputs with the same summary.

## Sources

The non-determination result is derived here from the four finite comparisons.
No external theorem about genetic diversity is assumed.
