# Density by counting charged contexts

This page relates, for an arbitrary minimizer applied to a string, the number of positions that the minimizer selects to the number of charged contexts of the string, and says what this gives for the density of the minimizer.

Let $\Sigma = \{0, 1, \dots, \sigma - 1\}$ be a fixed alphabet with $\sigma \ge 2$. A **minimizer** is a triple $(w, k, O)$ with integers $w, k \ge 1$ and a total order $O$ on $\Sigma^k$. A **window** is a string of length $w + k - 1$, i.e. $w$ overlapping $k$-mers; the minimizer maps a window to the position of its $O$-smallest $k$-mer, ties broken by taking the leftmost one. Given a string $S$, its windows are its substrings of length $w + k - 1$, and a position is **selected** if it is picked in at least one window of $S$. The **density** of the minimizer is the expected fraction of selected $k$-mer positions in a sufficiently long uniformly random string.

A **context** is a string of length $w + k$, i.e. two consecutive windows (equivalently $w + 1$ consecutive $k$-mers); the contexts of $S$ are its substrings of length $w + k$. It is **charged** if the minimizer picks different positions in its first and its last window.

**Lemma (specific density by charged contexts).** For a minimizer $(w, k, O)$, the number of selected positions in a string with at least one window is $1$ plus the number of its charged contexts, so the density equals the probability that a uniformly random context $c \in \Sigma^{w+k}$ is charged.

## Remarks

Zheng, Kingsford and Marçais state the count as Lemma 2 (Specific Density by Charged Contexts) of their paper on polar sets: "For a given sequence $S$ and a minimizer, the number of selected locations by the minimizer equals the number of charged contexts plus 1" (2021, Section 2.2.3). There they assume that "$S$ is relatively long compared to these parameters" (2021, Section 2.1), so the case of a string shorter than one window, which has no selected position and no context, stays implicit. In their earlier paper they write instead that "counting picked $k$-mers in a string is equivalent to counting charged contexts (in other words, only charged contexts contribute to the density)" (2020, Section 2.1), as the later paper also says informally before its Lemma 2; read as an equality of the two counts, this is one short of their Lemma 2's count, and their conclusion is that the density equals the probability that a uniformly random context is charged.

## Expansion

The count is Lemma 2 of Zheng, Kingsford and Marçais (2021, Section 2.2.3). Derived here, not stated in the sources: its proof, an example and the limit. In a string with at least one window, the positions picked by consecutive windows never decrease, since a window's pick is still the smallest $k$-mer of the next window unless it has left it or the new last $k$-mer is smaller. So a context is charged exactly when its last window picks a position to the right of every earlier pick, a position no earlier window selected, and an uncharged context selects nothing new. The selected positions are therefore the first window's pick and one new position for each charged context: their number is $1$ plus the number of charged contexts. For $w = 2$, $k = 1$, the dictionary order and $S = 010$, the windows $01$ and $10$ pick positions $0$ and $2$, so two positions are selected, while the only context, $010$, is the one charged context. The extra $1$ does not affect the density: in a uniformly random string of length $n \ge w + k$, each of the $n - w - k + 1$ contexts is uniformly random, so the expected fraction of selected positions is $\bigl(1 + (n - w - k + 1)\,p\bigr)/(n - k + 1)$, with $p$ the probability that a uniformly random context is charged, and this tends to $p$ as $n \to \infty$.

## Sources

- H. Zheng, C. Kingsford and G. Marçais, "Improved design and analysis of practical minimizers", Bioinformatics 36 (Suppl. 1) (2020), Section 2.1, <https://doi.org/10.1093/bioinformatics/btaa472> (PMC8248892).
- H. Zheng, C. Kingsford and G. Marçais, "Sequence-specific minimizers via polar sets", Bioinformatics 37 (Suppl. 1) (2021), Section 2.2.3 (Lemma 2), <https://doi.org/10.1093/bioinformatics/btab313> (PMC8686682).
