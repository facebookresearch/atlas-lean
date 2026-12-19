# Compatible haplotype pairs for an unphased genotype

At $L\ge 1$ biallelic loci, index the haplotypes in $H=\{0,1\}^L$ in a
fixed order. An unphased genotype $g\in\{0,1,2\}^L$ records the number
of copies of allele $1$ at each locus, without saying which chromosome
carries which allele. Its phase configurations are the pairs

$$
\mathcal C(g)=\{(b,c)\in H^2:b\le c,\ b+c=g\},
$$

where $\le$ compares indices and the sum is coordinatewise in the
integers. For $J=(b,c)$ write $w_J$ for the number of orders of the pair
($1$ if $b=c$, $2$ otherwise). For $a\in H$ its copy count in $J$ is
$m_J(a)=\mathbf 1_{b=a}+\mathbf 1_{c=a}$, with each indicator equal to
one when its subscript holds and zero otherwise.

## Depends on

- [Haplotype](../../../../Biology/population-genetics/selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/selection-recombination-equation/haplotype.md)

## Proof depends on

None.

## Sources

- Y. Yang et al., [*Efficiency of single-nucleotide polymorphism haplotype estimation from pooled DNA*](https://pmc.ncbi.nlm.nih.gov/articles/PMC165857/), PNAS 100 (2003), 7225–7230, Methods, opening paragraphs and configuration display for $K=1$; EM Algorithm, definition of the copy count after the M-step display.
