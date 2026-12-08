# Stationary inbreeding for half cousins

This page concerns breeding schemes with a stationary inbreeding level. For half cousins of a given separation, it asks which founder inbreeding coefficient comes back as the kinship of the pair, and so as the inbreeding of their child.

For members $a, b$ of a pedigree, the kinship coefficient $\phi_{ab}$ is the probability that a random allele from $a$ is identical by descent (IBD) with a random allele from $b$ at the same locus. The inbreeding coefficient of a child of $a$ and $b$ is $\phi_{ab}$, that is, the probability that its two alleles at a locus are IBD. Members $a, b$ of a pedigree are half cousins with separation $m$ and founder inbreeding $f$ if they are joined by a single non-collapsing pedigree path of length $m$ whose top-most member has inbreeding coefficient $f$, with no other relationship or inbreeding among the path members (Definition 1); $m = 0$ means $a = b$. For finite $m$,

$$\phi_{ab} = \frac{1 + f}{2^{m+1}}. \tag{7}$$

Here $\mathbb N_0$ is the set of nonnegative integers $0, 1, 2, \dots$, and a fixed point of a map $g$ is a value $f$ with $g(f) = f$.

**Proposition.** For each $m \in \mathbb N_0$ the map $f \mapsto (1 + f)/2^{m+1}$ has a unique fixed point $f^* \in (0, 1]$, namely $f^* = 1/(2^{m+1} - 1)$; half cousins of separation $m$ whose founder has inbreeding $f^*$ have kinship $f^*$, so a child of theirs again has inbreeding $f^*$. For $m = 2$ (half siblings) $f^* = 1/7$.

## Depends on

- [Kinship coefficient by Malécot's recursion](kinship.md)
- [Inbreeding coefficient under gene dropping](inbreeding.md)

## Proof depends on

- [Wright's path formula for kinship](kinship-eq-sum-paths.md)

## Expansion

Equation (7) is Wright's path formula with a single path of $m + 1$ individuals through the common ancestor.

## Sources

- M. D. Vigeland, Relatedness coefficients in pedigrees with inbred founders, Journal of Mathematical Biology 81 (2020), 185-207. <https://doi.org/10.1007/s00285-020-01505-x> (PMCID PMC7363742), Proposition 5.
