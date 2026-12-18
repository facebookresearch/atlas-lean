# Expected number of pairwise hybrid incompatibilities and hybrid viability in Orr's model

Two populations descend from a common ancestor that carries an ancestral allele at every locus.
Substitutions occur at distinct loci, numbered $1, 2, 3, \dots$ in the order in which they occur:
substitution $k$ fixes a derived allele at locus $k$ in one of the two populations, and no locus has a
second substitution. Every genotype of either population, and of their common ancestor, has fitness $1$.
A hybrid between the two populations carries the alleles of both populations at every locus, and an
incompatibility between two alleles acts whenever the hybrid carries both (dominance is ignored).
Incompatibilities involve pairs of alleles at two loci that have both had a substitution, and for
$1 \le j < k$ the only pair of alleles at loci $j$ and $k$ that can be incompatible is the derived allele of
substitution $k$ together with the allele that the other population carries at locus $j$: the derived
allele of substitution $j$ if that substitution occurred in the other population, and the ancestral allele
otherwise. Let $B_{jk} = 1$ if this pair is incompatible and $B_{jk} = 0$ otherwise, and let the $B_{jk}$,
$1 \le j < k$, be [independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
random variables with $P(B_{jk} = 1) = p$ for a fixed $p \in [0, 1]$. After $K \ge 0$ substitutions the
number of incompatibilities is

$$I_K = \sum_{1 \le j < k \le K} B_{jk},$$

a sum of $K(K - 1)/2$ terms. In the single-incompatibility model one incompatibility makes the hybrid
completely inviable or sterile, so that its fitness is $W_K = 1$ if $I_K = 0$ and $W_K = 0$ if $I_K \ge 1$.
Then, for every $K \ge 0$ and whichever population each substitution occurs in,

$$\mathbb E\, I_K = \frac{p\,K(K - 1)}{2}, \qquad \mathbb E\, W_K = P(I_K = 0) = (1 - p)^{K(K - 1)/2},$$

with $0^0 = 1$. So the probability that the two populations are reproductively isolated after $K$
substitutions is $S_K = 1 - (1 - p)^{K(K - 1)/2}$.

## Depends on

- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Expectation of a sum of indicators](../../../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md)

## Proof sketch

This argument is the page's own; Orr obtains (6) as the mean of a state-dependent Poisson process.
$I_K$ is the sum of the indicators of the $K(K - 1)/2$ events $\{B_{jk} = 1\}$, each of probability $p$, so
its expectation is $pK(K - 1)/2$, Orr's (6). The event $\{I_K = 0\}$ is the intersection of the events
$\{B_{jk} = 0\}$, $1 \le j < k \le K$, each of probability $1 - p$, so by independence its probability is
$(1 - p)^{K(K - 1)/2}$, Orr's (4); this is $\mathbb E\, W_K$, as $W_K$ is the indicator of that event.

## Remarks

The $K$th substitution can be incompatible with $K - 1$ loci of the other population, and the first cannot
cause any incompatibility (Orr, pp. 1806 and 1808), so $K$ substitutions allow $K(K - 1)/2$ possible
incompatibilities; Orr notes that (4) and (5) depend neither on the proportion of substitutions that occur in
each population nor on their order (p. 1808). Orr assumes that the probability that any set of loci is
incompatible is independent of whether other such sets are incompatible (p. 1810), and his (4) multiplies the
probabilities $1 - p$ over the pairs.

For small $p$ and large $K$, Orr approximates $S_K \approx 1 - e^{-K^2p/2}$, (5), and
$\mathbb E\, I_K \approx K^2p/2$, (6), and he concludes that, if $K$ grows roughly linearly in time, $S_K$
rises with the square of the time since divergence while it is small (p. 1808). These approximations are
not part of the statement above.

## Expansion

Derived here; no cited source states the following.

- The expected hybrid fitness $(1 - p)^{K(K - 1)/2}$ is at most the parental fitness $1$, since
  $0 \le 1 - p \le 1$, with equality exactly when $p = 0$ or the exponent $K(K - 1)/2$ is $0$, that is
  $K \le 1$.

## Sources

- H. A. Orr, "The population genetics of speciation: the evolution of hybrid incompatibilities", *Genetics* 139 (1995), 1805–1813, <https://doi.org/10.1093/genetics/139.4.1805>: p. 1806, "The basic model" and Figure 1 (incompatibilities between pairs of genes, no second substitution at a locus, no sterility or inviability on a pure-species background, possible incompatibilities only between the derived allele of a later substitution and the allele that the other population carries at an earlier diverged locus, and models that ignore dominance); p. 1808, "Single-incompatibility speciation", (4)–(6), and the independence of (4) and (5) from the proportion and order of substitutions in the two populations; p. 1810, independence of the incompatibilities of distinct sets of loci. Read in the scanned published version at Europe PMC (PMC1206504).
