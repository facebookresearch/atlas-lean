# Density of random minimizers via charged contexts

Let $\Sigma = \{0, 1, \dots, \sigma - 1\}$ be a fixed alphabet with $\sigma \ge 2$. A **minimizer** is a triple $(w, k, O)$ with integers $w, k \ge 1$ and a total order $O$ on $\Sigma^k$. A **window** is a string of length $w + k - 1$, i.e. $w$ overlapping $k$-mers; the minimizer maps a window to the position of its $O$-smallest $k$-mer, ties broken by taking the leftmost one. Given a string $S$, a position is **selected** if it is picked in at least one window of $S$. The **density** of the minimizer is the expected fraction of selected $k$-mer positions in a sufficiently long uniformly random string; the **density factor** is the density multiplied by $w + 1$. With $O$ the dictionary order the scheme is a lexicographic minimizer; with $O$ a uniformly random permutation of $\Sigma^k$ it is a **random minimizer**.

A **context** is a string of length $w + k$, i.e. two consecutive windows (equivalently $w + 1$ consecutive $k$-mers). It is **charged** if the minimizer picks different positions in its first and its last window.

**Lemma (charged contexts).** A context is charged if and only if the minimizer picks the first $k$-mer of the first window or the last $k$-mer of the last window.

Because selections can only move forward, the number of selected positions in a string with at least one window is $1$ plus the number of its charged contexts, so the density equals the probability that a uniformly random context $c \in \Sigma^{w+k}$ is charged.

**Theorem (density of random minimizers).** If $k > (3 + \epsilon) \log_\sigma (w + 1)$ for some fixed $\epsilon > 0$, the expected density of a random minimizer, over both the random string and the random order, is

$$\frac{2}{w + 1} + o\!\left(\frac{1}{w}\right) \qquad (w \to \infty).$$

This recovers, without the earlier heuristic independence assumptions on the string, the classical estimate $2/(w+1)$ for winnowing and minimizer schemes.

## Remarks

Zheng, Kingsford and Marçais state the count as Lemma 2 (Specific Density by Charged Contexts) of their paper on polar sets: "For a given sequence $S$ and a minimizer, the number of selected locations by the minimizer equals the number of charged contexts plus 1" (2021, Section 2.2.3). There they assume that "$S$ is relatively long compared to these parameters" (2021, Section 2.1), so the case of a string shorter than one window, which has no selected position and no context, stays implicit. In their earlier paper, the source of the Lemma and the Theorem, they write instead that "counting picked $k$-mers in a string is equivalent to counting charged contexts (in other words, only charged contexts contribute to the density)" (2020, Section 2.1), as the later paper also says informally before its Lemma 2; read as an equality of the two counts, this is one short of their Lemma 2's count, and their conclusion is that the density equals the probability that a uniformly random context is charged.

## Expansion

*Lemma.* If the first or last $k$-mer of the context is picked, it lies in only one of the two windows, so the two picks differ. Otherwise both windows pick a $k$-mer from their common part; if they picked different ones, both picks would lie in both windows and one of them would not be minimal, a contradiction.

*Theorem.* Let $I(c)$ be the event that the $w + 1$ $k$-mers of $c$ are not all distinct. Under the stated growth of $k$, a random context has $P(I(c)) = o(1/w)$. If all $k$-mers are distinct, then under a uniformly random order each of the $w + 1$ $k$-mers is the minimum with probability exactly $1/(w+1)$; by the lemma the context is charged exactly when the minimum is the first or the last $k$-mer, two disjoint events, so $P_O(c \text{ charged} \mid \overline{I(c)}) = 2/(w+1)$. Hence

$$\Big(1 - o(1/w)\Big)\frac{2}{w+1} \le P_{c,O}(c \text{ charged}) \le P(I(c)) + \frac{2}{w+1} = \frac{2}{w+1} + o(1/w).$$

The count is Lemma 2 of Zheng, Kingsford and Marçais (2021, Section 2.2.3). Derived here, not stated in the sources: its proof, an example and the limit. In a string with at least one window, the positions picked by consecutive windows never decrease, since a window's pick is still the smallest $k$-mer of the next window unless it has left it or the new last $k$-mer is smaller. So a context is charged exactly when its last window picks a position to the right of every earlier pick, a position no earlier window selected, and an uncharged context selects nothing new. The selected positions are therefore the first window's pick and one new position for each charged context: their number is $1$ plus the number of charged contexts. For $w = 2$, $k = 1$, the dictionary order and $S = 010$, the windows $01$ and $10$ pick positions $0$ and $2$, so two positions are selected, while the only context, $010$, is the one charged context. The extra $1$ does not affect the density: in a uniformly random string of length $n \ge w + k$, each of the $n - w - k + 1$ contexts is uniformly random, so the expected fraction of selected positions is $\bigl(1 + (n - w - k + 1)\,p\bigr)/(n - k + 1)$, with $p$ the probability that a uniformly random context is charged, and this tends to $p$ as $n \to \infty$.

## Related topics

- [Density of random minimizers](../random-minimizer-density.md): the theorem above as its formal statement, linked to its declaration.

## Sources

- H. Zheng, C. Kingsford and G. Marçais, "Improved design and analysis of practical minimizers", Bioinformatics 36 (Suppl. 1) (2020), Section 2.1 (Definitions 1–4, Lemma 1) and Section 2.3.1 (Theorem 3), <https://doi.org/10.1093/bioinformatics/btaa472> (PMC8248892).
- H. Zheng, C. Kingsford and G. Marçais, "Sequence-specific minimizers via polar sets", Bioinformatics 37 (Suppl. 1) (2021), Section 2.1 (Definition 1) and Section 2.2.3 (Definition 4, Lemma 2), the count of selected positions, <https://doi.org/10.1093/bioinformatics/btab313> (PMC8686682).
