# Orr's snowball theorem for Dobzhansky–Muller incompatibilities

This node covers H. A. Orr's snowball theorem (1995) for complex Dobzhansky–Muller incompatibilities, those involving $m \ge 2$ loci, between two allopatrically diverging lineages; the pairwise count and hybrid viability are on [Expected number of pairwise hybrid incompatibilities and hybrid viability in Orr's model](expected-pairwise-hybrid-incompatibilities.md), whose substitution model this page uses. Two lineages diverge from a common ancestor by $K$ substitutions at distinct loci, numbered $1, \dots, K$ in order of occurrence, each in one of the two lineages ($k_1$ in lineage 1, $k_2$ in lineage 2, $k_1 + k_2 = K$); no locus has a second substitution, and every genotype carried by either lineage during the divergence is fit. A derived allele can be incompatible only with alleles it has never been tested against: at an earlier substituted locus $j$, the derived allele of substitution $j$ if $j$ occurred in the other lineage, and the ancestral allele if $j$ occurred in the derived allele's own lineage, where the other lineage still carries the ancestral allele.

An $m$-locus allelic combination is a set $S$ of $m$ substituted loci together with a choice of the derived or the ancestral allele at each locus of $S$. It is untested if no genome of either lineage, at any time during the divergence, carries exactly that combination on $S$; every untested combination is present in the $F_1$ hybrid. Then for every $m \ge 2$, independently of which lineage each substitution occurred in:

1. The number of untested $m$-locus combinations is

    $$
    \binom{K}{m}\bigl(2^m - m - 1\bigr),
    $$

    because along each lineage the derived alleles on $S$ appear one at a time, so the two lineages together carry only $m + 1$ of the $2^m$ combinations on $S$. For $m = 2$ this is the $K(K - 1)/2$ of the pairwise page; of those pairs, $k_1 k_2$ are derived–derived and $\binom{k_1}{2} + \binom{k_2}{2}$ are derived–ancestral.

2. If each untested $m$-locus combination is an incompatibility with probability $p_m$, the expected number of $m$-locus incompatibilities is

    $$
    p_m \binom{K}{m}\bigl(2^m - m - 1\bigr) = \frac{p_m\,(2^m - m - 1)}{m!}\, K^m \bigl(1 + O(1/K)\bigr) \qquad (K \to \infty),
    $$

    so incompatibilities involving $m$ loci accumulate like $K^m$, faster than linearly in divergence: reproductive isolation "snowballs".

## Depends on

- [Expected number of pairwise hybrid incompatibilities and hybrid viability in Orr's model](expected-pairwise-hybrid-incompatibilities.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The combinatorial model of two-lineage substitution histories and the count $\binom{K}{m}(2^m - m - 1)$ of untested $m$-locus combinations, independent of the order and lineage of the substitutions.
2. The split of untested pairs into $k_1 k_2$ derived–derived and $\binom{k_1}{2} + \binom{k_2}{2}$ derived–ancestral pairs.
3. The expected number of $m$-locus incompatibilities and its growth like $K^m$, and like $t^m$ when substitutions occur at a constant rate in time.

## Sources

- H. A. Orr, "The population genetics of speciation: the evolution of hybrid incompatibilities", *Genetics* 139 (1995), 1805–1813.
- H. A. Orr and M. Turelli, "The evolution of postzygotic isolation: accumulating Dobzhansky–Muller incompatibilities", *Evolution* 55 (2001), 1085–1094.
