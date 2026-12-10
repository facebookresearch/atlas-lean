# Binary-sequence coding of DCJ breakpoints

This page compares genome evolution by random DCJs with a substitution model on binary sequences. When adjacencies are coded as sites of a binary sequence, it asks which sequence length and which number of substitution steps make the sequence model match the DCJ model on expected breakpoints.

Model a genome on $2g$ gene extremities as a matching of **adjacencies**: $a$ observed adjacencies between consecutive genes, completed to a perfect matching of $n$ adjacencies by adding telomeric and $f$ fictional elements. In the **mechanistic DCJ model**, each step picks one of the $n(n-1)$ equiprobable double cut-and-join operations on the completed genome, and $G_k$ is obtained from $G$ by $k$ random DCJs. A **breakpoint** of $G$ with respect to $G_k$ is an observed adjacency $AB$ of $G$ such that $A$ and $B$ are not adjacent in $G_k$. The DCJ breakpoint expectation is $\mathbb E[B_k] = a\,\frac{2n - 2}{2n - 1}\left[1 - \left(1 - \frac{1}{n-1} - \frac1n\right)^{k}\right]$.

Let $S$ be a binary sequence of length $N$. It evolves as a Markov chain in which each step flips one site, chosen uniformly, from 0 to 1 or from 1 to 0. Let $S_{k_s}$ be the sequence after $k_s$ flips, and let $D_{k_s}$ be the number of sites where $S$ and $S_{k_s}$ differ. The genomes $G$ and $G_k$ are coded by two aligned binary sequences: each site is a possible adjacency, with 1 if the adjacency is present in the genome and 0 otherwise.

**Proposition.** Coding adjacencies as sites of a binary sequence evolving by single-site flips, $\mathbb E[D_{k_s}] = \tfrac N2\big(1 - (1 - \tfrac2N)^{k_s}\big)$ differences after $k_s$ flips. This equals twice the DCJ breakpoint expectation if the sequence length is $N = 4a\frac{2n-2}{2n-1}$ ($\approx 4a$) and $k_s = k\,\dfrac{\log(1 - 1/n - 1/(n-1))}{\log(1 - 2/N)}$ ($\approx 4ka/n$); coding all absent adjacencies as sites, or none, biases the distance.

## Depends on

- [Exact expected number of breakpoints under DCJ](exact-expected-number-of-breakpoints-under-dcj.md)

## Proof depends on

- [Exact expected number of breakpoints under DCJ](exact-expected-number-of-breakpoints-under-dcj.md)

## Expansion

The factor four reflects that one DCJ changes four adjacency sites at once (two removed, two created), so a single-site substitution model matches it only after rescaling length and time by four, as in the Jukes–Cantor style saturation correction.

## Sources

- P. Biller, L. Guéguen, E. Tannier, "Moments of genome evolution by Double Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, the Proposition and Eq. (4), section "A link with sequence evolution", <https://doi.org/10.1186/1471-2105-16-S14-S7>, PMCID PMC4602343.
