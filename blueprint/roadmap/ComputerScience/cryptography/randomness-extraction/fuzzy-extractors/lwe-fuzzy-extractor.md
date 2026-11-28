# A computational fuzzy extractor from LWE (decode-then-extract)

Over the Hamming space $\mathbb{Z}_q^m$, let $\mathrm{Gen}(w)$ sample a uniform matrix $A \in \mathbb{Z}_q^{m \times (k+l)}$ and secret $s$, publish $p = (A, As + w)$ and output the first $k$ coordinates of $s$ as the key; $\mathrm{Rep}(w', p)$ subtracts $w'$, obtaining $(A, As + (w - w'))$, and applies a decoder for the random linear code $\{Ax : x \in \mathbb{Z}_q^{k+l}\}$: given $A$ and $Ax + e$ with $e$ of Hamming weight at most $t$, it returns $x$ (for example by trying random subsets of rows). For a distribution $\chi$ on $\mathbb{Z}_q^m$, whose coordinates need not be independent, decision LWE in dimension $l$ with error law $\chi$ asks to distinguish $(B, By + e)$, with $B$ uniform in $\mathbb{Z}_q^{m \times l}$, $y$ uniform in $\mathbb{Z}_q^l$ and $e \sim \chi$, from $(B, u)$ with $u$ uniform in $\mathbb{Z}_q^m$. If every efficient distinguisher has negligible advantage in this problem with $\chi$ the source distribution of the reading $w$, the scheme is a computationally secure fuzzy extractor: $(s_{1..k}, p)$ is indistinguishable from $(U, p)$.

## Proof sketch

The helper is an LWE sample with the reading as error. Hybrid: replace $As_{k+1..} + w$ by uniform using LWE in dimension $l$ (treating the key part as a known shift), after which the key coordinates are masked by uniform columns and hence independent of the helper.

## Depends on

- [Fuzzy extractor and secure sketch](fuzzy-extractor.md)

## Sources

- B. Fuller, X. Meng and L. Reyzin, "Computational Fuzzy Extractors", Information and Computation 275, 2020, Construction 4.1, Definition 4.5 and Lemma 4.7.
