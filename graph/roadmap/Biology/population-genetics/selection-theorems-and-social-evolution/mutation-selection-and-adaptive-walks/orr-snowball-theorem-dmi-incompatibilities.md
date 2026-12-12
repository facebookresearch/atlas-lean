# Orr's snowball theorem for Dobzhansky–Muller incompatibilities

This node covers H. A. Orr's snowball theorem (1995) quantifying the accumulation of postzygotic reproductive isolation via Dobzhansky–Muller incompatibilities (DMIs) between two allopatrically diverging populations. Suppose two isolated lineages diverge from a common ancestor by accumulating $K$ total allelic substitutions (say $k_1$ in lineage 1 and $k_2$ in lineage 2, $k_1 + k_2 = K$). Each newly derived allele can interact epistatically with all previously substituted alleles in the other lineage and with ancestral alleles at loci not yet substituted in its own lineage; if each untested derived–derived or derived–ancestral pair has small independent probability $p$ of causing hybrid inviability or sterility, then the expected number of pairwise DMIs grows quadratically with $K$:

$$
\mathbb{E}[I_2(K)] = \frac{p}{2}\, K(K - 1),
$$

and more generally $m$-locus complex incompatibilities accumulate as $\Theta(K^m)$ (so reproductive isolation "snowballs" faster than linearly with divergence time).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Combinatorial model of two-lineage allelic substitution histories and exact enumeration of untested pairwise and $m$-way allele combinations in $F_1$ and $F_2$ hybrids.
2. Exact formula and quadratic growth theorem $\mathbb{E}[I_2(K)] = \Theta(K^2)$ for pairwise DMIs, distinguishing derived–derived from derived–ancestral incompatibilities.
3. Generalization to $m$-locus epistatic incompatibilities growing as $\Theta(K^m)$ and to continuous-time Poisson substitution clocks ($\mathbb{E}[I_2(t)] \propto t^2$).

## Sources

- H. A. Orr, "The population genetics of speciation: the evolution of hybrid incompatibilities", *Genetics* 139 (1995), 1805–1813.
- H. A. Orr and M. Turelli, "The evolution of postzygotic isolation: accumulating Dobzhansky–Muller incompatibilities", *Evolution* 55 (2001), 1085–1094.
