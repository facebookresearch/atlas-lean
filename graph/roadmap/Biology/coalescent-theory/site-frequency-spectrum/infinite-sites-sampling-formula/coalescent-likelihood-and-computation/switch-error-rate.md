# Switch-error rate between diploid phase configurations

Let the reference and inferred phase configurations be compatible with the same complete diploid genotype at $L\ge 1$ loci. Let $h$ be the number of loci where the two alleles differ. For $h\ge 2$, enumerate those loci as $1\le t_1<\cdots<t_h\le L$. Choose an ordering of the two haplotypes in each configuration, and for $1\le j\le h$ let $e_j=0$ if the first haplotypes agree at $t_j$, and $e_j=1$ otherwise. The switch-error rate is

$$
\frac{\bigl|\{j\in\{1,\ldots,h-1\}:e_j\ne e_{j+1}\}\bigr|}{h-1}.
$$

Exchanging the haplotypes in either configuration complements every $e_j$ and leaves the adjacent comparisons unchanged. For $h<2$ there is no switch opportunity, so the rate is undefined.

## Depends on

- [Phase configurations compatible with a diploid genotype](diploid-phase-configurations.md)

## Proof depends on

None.

## Sources

- S. R. Browning and B. L. Browning, “Haplotype phasing: existing methods and new developments,” Nature Reviews Genetics 12 (2011), 703–714, doi:10.1038/nrg3054, Box 2.
