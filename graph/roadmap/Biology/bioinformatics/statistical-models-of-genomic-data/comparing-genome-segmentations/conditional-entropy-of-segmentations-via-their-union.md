# Conditional entropy of segmentations via their union

Let $n \ge 1$. A segmentation $P$ of the positions $0, 1, \dots, n-1$ is given by its block lengths, an ordered list $(\ell_1, \dots, \ell_k)$ of positive integers with $\ell_1 + \dots + \ell_k = n$. Its block $i$ is the set of positions $t$ with $\ell_1 + \dots + \ell_{i-1} \le t < \ell_1 + \dots + \ell_i$, so the blocks are nonempty, contiguous, in order, and cover every position (position $t$ is position $t+1$ in one-based numbering). Its boundary set is $\{0,\ \ell_1,\ \ell_1 + \ell_2,\ \dots,\ n\}$; it contains both endpoints $0$ and $n$ and determines $P$.

Sample one position $X$ uniformly from the $n$ positions, and write $P(X)$ for the index of the block of $P$ that contains it. The [segment law](../../../../InformationTheory/entropy-and-mutual-information/entropy-of-interval-segmentations/segment-law.md) of $P$ is the law of $P(X)$, so a block is chosen with probability its length divided by $n$, not uniformly among blocks. The [entropy](../../../../InformationTheory/entropy-and-mutual-information/entropy-of-interval-segmentations/entropy.md) of $P$ is the Shannon entropy of $P(X)$ in bits,

$$H(P) = -\sum_{i} \Pr[P(X) = i]\,\log_2 \Pr[P(X) = i].$$

For a second segmentation $Q$ of the same $n$ positions, read both labels at the same position $X$: the [joint law](../../../../InformationTheory/entropy-and-mutual-information/entropy-of-interval-segmentations/joint-law.md) is the law of the pair $(Q(X), P(X))$. The [conditional entropy](../../../../InformationTheory/entropy-and-mutual-information/entropy-of-interval-segmentations/conditional.md) of $P$ given $Q$, in bits, is

$$H(P \mid Q) = -\sum_{j} \sum_{i} \Pr[Q(X) = j,\ P(X) = i]\,\log_2 \frac{\Pr[Q(X) = j,\ P(X) = i]}{\Pr[Q(X) = j]},$$

where a term whose joint probability is $0$ is $0$.

Let $U$ be the [common refinement](../../../../InformationTheory/entropy-and-mutual-information/entropy-of-interval-segmentations/refinement.md) of $P$ and $Q$: the segmentation of the same $n$ positions whose boundary set is the union of the boundary sets of $P$ and $Q$, endpoints included. Then

$$H(P \mid Q) = H(U) - H(Q).$$

This is an equality for every pair of segmentations of the same $n \ge 1$ positions; the case $n = 0$, with no position to sample, is excluded.

## Remarks

**Largest entropy and extreme cases.** Always $H(P) \le \log_2 n$, with equality when every block of $P$ is a single position. If $Q$ has only one block, then $U = P$ and $H(Q) = 0$, so $H(P \mid Q) = H(P)$: knowing the block of $Q$ says nothing about the block of $P$. In the other direction $H(Q \mid P) = 0$ for every $P$. If instead every block of $Q$ is a single position, then $U = Q$, so $H(P \mid Q) = 0$ and $H(Q \mid P) = \log_2 n - H(P)$. These are the bound and the examples that Haiminen, Mannila and Terzi (2007) discuss around their Lemma 1 (Methods, "Comparing segmentations"). They therefore call two segmentations similar only when both conditional entropies are small. They add, without proof, that the lemma lets both conditional entropies be computed in time linear in the numbers of blocks, and that the sum $H(P \mid Q) + H(Q \mid P)$ can be small for quite different segmentations. Neither claim is part of the statement above.

## Sources

- N. Haiminen, H. Mannila, E. Terzi, "Comparing segmentations by applying randomization techniques", BMC Bioinformatics 8:171 (2007), Methods, "Comparing segmentations": the definitions of segmentation entropy and conditional entropy, Lemma 1 and its proof, and the examples and discussion after it, <https://doi.org/10.1186/1471-2105-8-171>, PMCID: PMC1904250.
