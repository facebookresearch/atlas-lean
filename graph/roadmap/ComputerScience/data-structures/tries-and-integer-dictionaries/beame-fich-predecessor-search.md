# Beame–Fich theorem: tight cell-probe bounds for static predecessor search

Static predecessor search over a universe of $w$-bit integers has an exact, tight cell-probe complexity strictly intermediate between $\log \log U$ (van Emde Boas) and $\log n / \log \log n$ (fusion trees).

**Theorem (Beame and Fich, 1999/2002).** Consider the static predecessor problem: store a set $S \subseteq \{0, 1, \dots, 2^w - 1\}$ of $n$ keys so that for any query $x \in \{0, 1, \dots, 2^w - 1\}$ one returns $\max\{y \in S : y \le x\}$. Let $w = \log_2 U$ be the word size in bits.

1. (**Cell-probe lower bound**) For any deterministic static data structure using $n^{O(1)}$ cells of $w^{O(1)}$-bit words: (a) for every word length $w$, there exists a set size $n$ for which worst-case predecessor queries require time $\Omega\!\left(\frac{\log w}{\log \log w}\right)$; and (b) for every set size $n$, there exists a word length $w$ for which worst-case predecessor queries require time $\Omega\!\left(\sqrt{\frac{\log n}{\log \log n}}\right)$.
2. (**Matching upper bound**) For every $n$, $w$, and constant $\varepsilon > 0$, there exists a static data structure using $O(n^{1+\varepsilon})$ words of space (and a deterministic variant in $n^{O(1)}$ words) that answers every predecessor query in worst-case time $O\!\left(\min\!\left(\frac{\log w}{\log \log w}, \sqrt{\frac{\log n}{\log \log n}}\right)\right)$.

In particular, there is a threshold word length $w = 2^{\Theta(\sqrt{\log n \cdot \log \log n})}$ where both branches meet at $\Theta(\sqrt{\log n / \log \log n})$.

## Depends on

- [Static cell-probe structure with space $S$ and query time $t$](../cell-sampling-and-range-counting-lower-bounds/static-cell-probe-structure.md)

## Proof depends on

- [Static cell-probe structure with space $S$ and query time $t$](../cell-sampling-and-range-counting-lower-bounds/static-cell-probe-structure.md)

## Expansion

Formalize static predecessor search in the asymmetric two-party communication model (Alice holds query $x \in [U]$ and sends $a$-bit messages; Bob holds set $S \in \binom{[U]}{n}$ and sends $b$-bit messages, where a $t$-probe cell-probe structure with space $s$ and word size $w$ gives a $t$-round protocol with $a = \log s$ and $b = w$). Prove the Beame–Fich round-elimination lower bound on the asymmetric communication game (constructing a hard recursive tree distribution over $S$ and $x$ where each round reduces universe bit-length $\log U$ by a power and set size $n$ by a factor, giving $t = \Omega(\min(\log\log U / \log\log\log U, \sqrt{\log n / \log\log n}))$). Build the matching recursive multi-way search tree combining fusion-tree nodes and hash-indexed van Emde Boas levels.

## Sources

- P. Beame and F. E. Fich, "Optimal bounds for the predecessor problem and related problems", *Journal of Computer and System Sciences* 65(1) (2002), 38–72 (conference version: *STOC 1999*, 295–304).
