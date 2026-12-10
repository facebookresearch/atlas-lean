# Irredundant common subwords and matching statistics

**Setting.** Let $s_1, s_2$ be strings with $|s_1| = n$ and $|s_2| = m$, with positions counted from $0$. The **matching statistic** $l_{s_1}(i)$ of $s_1$ against $s_2$ at a position $i$ is the length of the longest substring of $s_1$ starting at position $i$ that also occurs in $s_2$, so $l_{s_1}(i) = 0$ for $i \ge n$. A *common subword* is a nonempty string occurring in both. A common subword $v$ **covers** an occurrence of another common subword $w \ne v$ when that occurrence lies inside an occurrence of $v$ in the same string.

**Definition 1 (irredundant common subword).** A common subword $w$ of $s_1$ and $s_2$ is irredundant if at least one of its occurrences in $s_1$ or $s_2$ is not covered by other common subwords; otherwise it is redundant. Let $I_{s_1, s_2}$ be the set of irredundant common subwords.

$I_{s_1, s_2}$ is finite with $|I_{s_1, s_2}| \le m + n$. A compact generalized suffix tree of $s_1$ and $s_2$ exists, and on any such tree a fixed extraction machine halts within $32(m + n + 1)$ steps, holds at most $64(m + n + 1)$ memory cells (as `extractionSpace` counts them) at every step, and outputs distinct tree nodes whose words are pairwise distinct and are exactly the elements of $I_{s_1, s_2}$.

**Proposition 1.** The matching statistics $l_{s_1}(i)$ can be computed by combining only the irredundant common subwords of $s_1$ and $s_2$: superimposing, on every occurrence $k$ of every $w \in I_{s_1, s_2}$ in $s_1$, the score vector $l_w[j] = |w| - j + 1$, one has, at every position $i$,

$$l_{s_1}(i) = \max\{ l_w[j] : w \in I_{s_1, s_2}, \ k + j - 1 = i, \ k \text{ an occurrence of } w \text{ in } s_1 \},$$

where $j = 1, \dots, |w|$ and $k$ is the zero-based start position of the occurrence, so that its $j$-th letter sits at position $k + j - 1$, and a maximum over no scores is $0$. Moreover, no irredundant subword with an occurrence in $s_1$ that is not covered by other common subwords can be omitted: without it, the maximum at that occurrence's start $k$ falls below $l_{s_1}(k)$.

## Remarks

The source's proof of Proposition 1 prints the index condition as $k + j = i$, which is off by one under the conventions above.

## Sources

- M. Comin, D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods (Definitions 1-2, Proposition 1, Discovery of the irredundant common subwords, distance-like measure), <https://doi.org/10.1186/1748-7188-7-34> (PMC3549825).
