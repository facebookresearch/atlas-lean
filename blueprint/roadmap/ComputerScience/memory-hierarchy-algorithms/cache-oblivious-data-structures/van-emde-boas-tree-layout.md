# Recursive van Emde Boas tree layout

The recursive van Emde Boas layout maps a complete binary search tree of $N$ nodes into a contiguous array by recursively splitting into a top subtree followed by its bottom subtrees, enabling parameter-free spatial locality across all block sizes.

Let $T$ be a complete binary tree of height $h \ge 1$ containing $N = 2^h - 1$ nodes (numbered by root-to-leaf levels $0, 1, \dots, h - 1$). The *van Emde Boas layout* $\mathrm{vEB}(T)$ arranges the nodes of $T$ into a contiguous linear array of length $N$ recursively:

- **Base case ($h = 1$).** The single-node tree is stored in one array slot.
- **Recursive step ($h \ge 2$).** Following Bender, Demaine, and Farach-Colton (Section 2.1), split $T$ into a *bottom* height $h_{\mathrm{bot}} = 2^{\lfloor \log_2(h - 1) \rfloor}$ (a power of two strictly smaller than $h$) and a *top* height $h_{\mathrm{top}} = h - h_{\mathrm{bot}} \in [1, h_{\mathrm{bot}}]$. (Prokop's original Section 10.2 variant instead chooses $h_{\mathrm{top}} = \lfloor h / 2 \rfloor$ and $h_{\mathrm{bot}} = \lceil h / 2 \rceil$, which differs at heights such as $h = 6$ where the power-of-two rule gives $(h_{\mathrm{top}}, h_{\mathrm{bot}}) = (2, 4)$ rather than $(3, 3)$.) This cut decomposes $T$ into:
  1. one *top subtree* $T_0$ of height $h_{\mathrm{top}}$ with $2^{h_{\mathrm{top}}} - 1$ nodes; and
  2. $k = 2^{h_{\mathrm{top}}}$ disjoint *bottom subtrees* $T_1, \dots, T_k$, each of height $h_{\mathrm{bot}}$ with $2^{h_{\mathrm{bot}}} - 1$ nodes.

The array layout $\mathrm{vEB}(T)$ places $\mathrm{vEB}(T_0)$ contiguously first, followed immediately by the contiguous layouts $\mathrm{vEB}(T_1), \dots, \mathrm{vEB}(T_k)$ in left-to-right order. This layout depends only on $N$ and is independent of the cache size $Z$ and cache-line size $L$.

## Depends on

- [The ideal-cache model](../cache-oblivious-algorithms/the-ideal-cache-model.md)
- [Cache complexity and cache-oblivious algorithms](../cache-oblivious-algorithms/cache-complexity-and-cache-oblivious-algorithms.md)

## Proof depends on

- [The ideal-cache model](../cache-oblivious-algorithms/the-ideal-cache-model.md)

## Sources

- M. A. Bender, E. D. Demaine and M. Farach-Colton, "Cache-Oblivious B-Trees", *SIAM Journal on Computing* 35(2):341–358, 2005, [doi:10.1137/S0097539701389956](https://doi.org/10.1137/S0097539701389956), Section 2.1.
- H. Prokop, *Cache-Oblivious Algorithms*, Master's thesis, Massachusetts Institute of Technology, 1999, [https://dspace.mit.edu/entities/publication/504b13f7-fc01-41d2-8537-269b0267d51f](https://dspace.mit.edu/entities/publication/504b13f7-fc01-41d2-8537-269b0267d51f), Section 10.2.
