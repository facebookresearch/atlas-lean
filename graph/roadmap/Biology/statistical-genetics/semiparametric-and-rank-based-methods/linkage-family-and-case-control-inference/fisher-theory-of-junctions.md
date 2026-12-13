# Fisher's theory of junctions

In a population founded from two lines and then randomly mating, the expected number of junctions between founder-origin segments per chromosome grows toward a finite limit set by population size and map length.

Let a population of $N$ diploid individuals be founded from two inbred lines and then randomly mate without selection, let a chromosome have map length $L$ Morgans with Poisson crossovers (no interference), and let $H_0$ be the initial probability that two homologous gene copies descend from different founding lines.

**Theorem (Fisher, 1954).** Under the hypotheses above the expected number of junctions on a random chromosome after $t$ generations is

$$
\mathbb{E}J_t=2N\,L\,H_0\Bigl[1-\Bigl(1-\frac{1}{2N}\Bigr)^t\Bigr],
$$

which grows like $LH_0t$ for $t\ll N$ and approaches $2NLH_0$ as heterozygosity for founder origin is lost.

## Depends on

None.

## Proof depends on

- [Haldane's map function](../../../population-genetics/linkage-disequilibrium-and-haldane-s-map-functio/haldane.md)
- [Genome-wide IBD sharing between distant relatives](../../../quantitative-genetics/gene-dropping-and-identity-by-descent/genome-wide-ibd-sharing-between-distant-relatives.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Founder-origin segments and junctions.
2. Recursion for junction creation and loss by drift.
3. Asymptotic junction density and segment lengths.

## Sources

- [R. A. Fisher, *A fuller theory of 'junctions' in inbreeding*, Heredity 8 (1954), 187-197](https://doi.org/10.1038/hdy.1954.17)
