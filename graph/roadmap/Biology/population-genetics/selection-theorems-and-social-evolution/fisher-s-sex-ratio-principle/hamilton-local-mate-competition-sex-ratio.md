# Hamilton's local mate competition optimal sex-ratio theorem

This node covers W. D. Hamilton's local mate competition (LMC) theorem (1967) showing how structured mating breaks Fisher's 1:1 sex ratio in favor of female-biased broods. Suppose an infinite population is subdivided into patches each colonized by $n \ge 1$ unrelated mated foundresses who produce equal clutch sizes; all offspring mate strictly at random within their natal patch, males die, and mated females disperse globally to found the next generation. Let $r \in (0, 1)$ be the resident proportion of sons and $r'$ a mutant strategy. Maximizing the mutant's expected number of grand-offspring (via daughters and via sons' share of patch matings) yields the unique evolutionarily stable proportion of sons:

$$
r^* = \frac{n - 1}{2n}
$$

for diploid inheritance (and $r^* = \frac{(n-1)(2n-1)}{n(4n-1)}$ under haplodiploid arrhenotoky, accounting for inbred relatedness asymmetry), recovering Fisher's $1/2$ only as $n \to \infty$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of Hamilton's $n$-foundress patch-mating life cycle and exact mutant fitness function $W(r', r)$ in the diploid model.
2. Proof that $r^* = (n-1)/(2n)$ is the unique uninvadable (ESS) sex ratio for every $n \ge 2$ and that the $n = 1$ limit selects for the minimal number of sons needed to fertilize all sisters.
3. Derivation of the haplodiploid LMC ESS $r^* = \frac{(n-1)(2n-1)}{n(4n-1)}$ incorporating sibling inbreeding and relatedness asymmetry.

## Sources

- W. D. Hamilton, "Extraordinary sex ratios", *Science* 156 (1967), 477–488.
- P. D. Taylor and M. G. Bulmer, "Local mate competition and the sex ratio", *Journal of Theoretical Biology* 86 (1980), 409–419.
