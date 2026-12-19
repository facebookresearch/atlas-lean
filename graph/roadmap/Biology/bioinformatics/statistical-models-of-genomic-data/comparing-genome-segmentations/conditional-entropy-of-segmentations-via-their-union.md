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

**The source's claims beyond the statement above.** Haiminen, Mannila and Terzi (2007), Methods, "Comparing segmentations", after the definition of $H(P)$, for a sequence of length $N$: "The maximum value that the entropy of a segmentation can have is log N." The source states this without proof. After the definition of the conditional entropy: "That is, the conditional entropy of segmentation P given segmentation Q is the expected amount of information we need to identify the segment of P a point belongs to, given that we know the segment of this point in Q." Before Lemma 1, where $k_p$ and $k_q$ are the numbers of segments of $P$ and $Q$: "The following lemma gives an efficient algorithm for computing the conditional entropies between two segmentations. The algorithm runs in time O (kp + kq)." The source does not spell out the algorithm or prove the time bound.

After the proof of Lemma 1: "For example, consider the case where segmentation Q consists of a single segment. Then, using Lemma 1 we can verify our intuition that knowledge about Q gives us no information about P, i.e., H (P|Q) = H (P). However, notice that H (Q|P) = 0, for any P." Next paragraph: "Consider also the case where Q consists of N segments where each segment has length 1. In this case, H (P|Q) = 0, that is, Q gives lots of information about P, irrespective of the structure of P. As before, observe that H (Q|P) = log N - H (P). Thus, if P has low entropy, the value of H (Q|P) is large." Next paragraph: "Rather, we can conclude that segmentations P and Q are similar only if both H (P|Q) and H (Q|P) are small. Even when using the entropy distance between two segmentations (see [25]), defined as DH (P, Q) = H (P|Q) + H (Q|P), we can get small values to segmentations that are quite different. We show in the experimental section that considering the two conditional entropies separately gives more accurate results than using their sum." The source gives no example of segmentations that are quite different with a small entropy distance. Abstract, Results: "Our example applications include isochore detection and the discovery of coding-noncoding structure."

## Sources

- N. Haiminen, H. Mannila, E. Terzi, "Comparing segmentations by applying randomization techniques", BMC Bioinformatics 8:171 (2007), Abstract (Results) and Methods, "Comparing segmentations": the definitions of segmentation entropy and conditional entropy, Lemma 1 and its proof, and the examples and discussion after it, <https://doi.org/10.1186/1471-2105-8-171>, PMCID: PMC1904250.
