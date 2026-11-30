# Star discrepancy of the Halton sequence

This node is still to be broken down. It covers the Halton sequence and its low-discrepancy bound.

**Definitions.** For an integer base $b \ge 2$, write each integer $i \ge 0$ in base $b$ as $i = \sum_{k \ge 0} d_k(i)\, b^k$ with digits $d_k(i) \in \{0, \dots, b-1\}$, only finitely many nonzero. The *radical inverse* of $i$ in base $b$ is

$$\phi_b(i) = \sum_{k \ge 0} d_k(i)\, b^{-k-1} \in [0, 1),$$

the base-$b$ expansion of $i$ reflected about the radix point. The *van der Corput sequence* in base $b$ is $x_i = \phi_b(i-1)$, $i \ge 1$. Let $p_j$ be the $j$-th prime ($p_1 = 2$, $p_2 = 3$, ...). The *Halton sequence* in dimension $d$ is $x_1, x_2, \dots \in [0,1)^d$ with

$$x_{ij} = \phi_{p_j}(i - 1), \qquad i \ge 1,\ 1 \le j \le d.$$

**Theorem.** Fix $d \ge 1$. The first $n \ge 2$ points of the Halton sequence have [star discrepancy](star-discrepancy.md)

$$D_n^*(x_1, \dots, x_n) \le \frac{1}{n\, d!} \prod_{j=1}^d \left( \frac{\lfloor p_j/2 \rfloor \log n}{\log p_j} + d \right) + O\!\left( \frac{(\log n)^{d-1}}{n} \right) \qquad (n \to \infty).$$

In particular $D_n^* = O(n^{-1} (\log n)^d)$: the Halton sequence is a low-discrepancy sequence, and by the [Koksma–Hlawka inequality](koksma-hlawka-inequality.md) its equal-weight rule integrates functions of bounded Hardy–Krause variation with error $O(n^{-1}(\log n)^d)$.

The bases must be pairwise coprime for equidistribution. The source states the stratification this gives for $d = 2$ ($n = 2^a 3^b$ consecutive points put exactly one point in each of $n$ congruent rectangles) and, more generally, that the projection of $n = \prod_j p_j^{a_j}$ consecutive points onto the coordinates in a subset $u$ places $\prod_{j \notin u} p_j^{a_j}$ points in each of $\prod_{j \in u} p_j^{a_j}$ congruent boxes. With all $d$ coordinates this is one point in each of the $n$ boxes $\prod_j [\ell_j p_j^{-a_j}, (\ell_j + 1) p_j^{-a_j})$, by the same radical-inverse argument (the Chinese remainder theorem on the last $a_j$ base-$p_j$ digits).

## Expansion

A good expansion has: a definition page for the radical inverse and the Halton sequence; the elementary stratification property of blocks of $\prod_j p_j^{a_j}$ consecutive points (by the Chinese remainder theorem on the last $a_j$ digits); the one-dimensional bound for the van der Corput sequence (the source's Theorem 15.6); and the $d$-dimensional bound above, whose proof follows Atanassov (2004) as presented in Chapter 2 of Dick and Pillichshammer, *Digital Nets and Sequences* (Cambridge, 2010), the reference the source gives. The last step needs that book, or Atanassov's paper, opened for its theorem numbers and its explicit lower-order term.

## Depends on

- [Star discrepancy](star-discrepancy.md)

## Proof depends on

- [Star discrepancy](star-discrepancy.md)

## Sources

- A. B. Owen, *Practical Quasi-Monte Carlo Integration*, draft of January 2023, <https://artowen.su.domains/mc/practicalqmc.pdf>: §15.5 (van der Corput and Halton sequences): the radical inverse, equation (15.14), the van der Corput sequence, Definition 15.2 (the Halton sequence), the stratification remark for $n = \prod_j p_j^{a_j}$, and Theorem 15.7, equation (15.15), with its attribution to Atanassov (2004) through Dick and Pillichshammer (2010).
