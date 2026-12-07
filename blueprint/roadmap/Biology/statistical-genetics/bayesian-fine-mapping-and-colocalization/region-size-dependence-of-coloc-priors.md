# Region-size dependence of coloc priors

How do the prior probabilities of the regional colocalization hypotheses depend on the number of SNPs in the region when the per-SNP priors stay fixed? This page compares colocalization with association to one trait only and with two distinct causal variants.

In the single-causal-variant colocalization model for two traits on a region of $n$ SNPs, the per-SNP prior probabilities are $p_1$ (causal for trait 1 only), $p_2$ (trait 2 only) and $p_{12}$ (both traits). The regional hypotheses are $H_1$ (association with trait 1 only), $H_2$ (association with trait 2 only), $H_3$ (association with both traits, through distinct causal variants) and $H_4$ (association with both traits, through one shared causal variant). $P(H_i)$ is the prior probability of $H_i$.

**Theorem.** The prior probabilities of the regional hypotheses are approximately $P(H_1) \approx n p_1$, $P(H_2) \approx n p_2$, $P(H_4) \approx n p_{12}$ (one shared causal variant) and $P(H_3) \approx n(n-1) p_1 p_2$ (two distinct causal variants). Hence the prior odds $H_4 : H_1$ equal $p_{12}/p_1$ for every $n$, while
$$\frac{P(H_4)}{P(H_3)} \approx \frac{p_{12}}{(n-1)\, p_1 p_2}$$
decreases in $n$: the same per-SNP priors favour distinct causal variants over colocalization as regions grow.

## Depends on

- [The five colocalization hypotheses](coloc-hypothesis.md)
- [Colocalization prior parameters](coloc-prior.md)

## Proof depends on

- [The five colocalization hypotheses](coloc-hypothesis.md)
- [Colocalization prior parameters](coloc-prior.md)

## Expansion

$H_3$ and $H_4$ both put exactly one causal variant per trait in the region, but $H_3$ can be realized in $n(n-1)$ ordered ways and $H_4$ in only $n$, which explains the region-size effect.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; section "The importance and elicitation of prior parameter values", Fig 2).
