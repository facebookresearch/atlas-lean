# Hochbaum–Maass shifting strategy

Covering n points in fixed dimension d by the fewest closed balls of a given diameter, or by the fewest axis-parallel boxes of given side lengths, has a polynomial-time approximation scheme: shifted grids lose a factor of at most (1 + 1/ℓ)^d, and each grid cell is solved exactly by enumerating canonical positions.

**Theorem (Hochbaum and Maass, 1985).** Fix $d \ge 1$. An instance is a finite set $P$ of $n \ge 1$ points in $\mathbb{R}^d$ together with either (a) a number $D > 0$, the objects being all closed balls of diameter $D$, or (b) numbers $D_1, \dots, D_d > 0$, the objects being all boxes $\prod_{i=1}^{d} [a_i, a_i + D_i]$ with $a \in \mathbb{R}^d$; let $\mathrm{OPT}$ be the least number of objects whose union contains $P$. For every integer $\ell \ge 1$ there is a deterministic algorithm that outputs a cover of $P$ by at most $(1 + 1/\ell)^d\, \mathrm{OPT}$ objects in time $(2n)^{c_d \ell^d}$, where $c_d$ depends only on $d$, in the real RAM with unit-cost arithmetic, comparisons, square roots and floor. In particular both covering problems admit polynomial-time approximation schemes.

## Expansion

Shifting. Put $D_i = D$ in case (a). For a shift vector $\sigma \in \{0, \dots, \ell - 1\}^d$ partition $\mathbb{R}^d$ into half-open cells $\prod_i [(\sigma_i + j_i \ell) D_i, (\sigma_i + (j_i + 1)\ell) D_i)$, $j \in \mathbb{Z}^d$, solve each nonempty cell exactly, take the union, and return the best of the $\ell^d$ covers. For an object $O$ of an optimal cover, its $i$-th coordinate extent is a closed interval of length $D_i$, which meets at most two consecutive slabs $[j D_i, (j+1) D_i)$ and so crosses at most one slab boundary, and that boundary is a cell boundary for exactly one value of $\sigma_i$. Hence $O$ contains points of at most $\prod_i (1 + \chi_i(\sigma_i))$ cells, where $\chi_i(\sigma_i) = 1$ for at most one $\sigma_i$; averaging over $\sigma$ gives at most $(1 + 1/\ell)^d$. Restricting an optimal cover to the points of a cell covers that cell, so the sum over cells of the cell optima, averaged over $\sigma$, is at most $(1 + 1/\ell)^d\, \mathrm{OPT}$, and the minimum over $\sigma$ is no larger.

Exact cells. A cell of side $\ell D$ is covered by $\lceil \ell \sqrt{d} \rceil^d$ balls (subcubes of diameter at most $D$), and a cell of sides $\ell D_i$ by $\ell^d$ boxes, so a cell optimum uses at most $m_d = O_d(\ell^d)$ objects. Every covering object may be replaced by a canonical one covering the same points of the cell: a box can be translated so that each $a_i$ equals the least $i$-th coordinate of a covered point ($n_C^d$ candidates for a cell with $n_C$ points); for balls of radius $D/2$, the centres covering a set $Q$ form the convex set $\bigcap_{q \in Q} B(q, D/2)$, a cell of the arrangement of these balls in centre space, and by Helly's theorem applied to these sets and the convex set of points lexicographically below its lexicographic minimum, that minimum is already the lexicographic minimum of the intersection of at most $d$ of the balls, computable with $O_d(1)$ arithmetic operations and square roots. Enumerating all choices of at most $m_d$ candidates and checking coverage costs $n_C^{O(d\, m_d)}$ per cell; summing over at most $n$ nonempty cells and $\ell^d$ shifts gives $(2n)^{c_d \ell^d}$.

Key unstated prerequisites needed before this node is ready for formalization:

- The shifting lemma: averaging the number of cells an object meets over all grid shifts
- Canonical positions of boxes and balls covering a given point set (lexicographic minima, Helly's theorem)
- Exhaustive search over bounded-size covers inside one grid cell

## Depends on

- [Approximation algorithms and approximation ratios](../../../approximation-algorithms/approximation-algorithms-and-approximation-ratios.md)

## Proof depends on

- [Approximation algorithms and approximation ratios](../../../approximation-algorithms/approximation-algorithms-and-approximation-ratios.md)

## Sources

- D. S. Hochbaum and W. Maass, "Approximation schemes for covering and packing problems in image processing and VLSI", *Journal of the ACM* 32(1) (1985), 130–136, [https://doi.org/10.1145/2455.214106](https://doi.org/10.1145/2455.214106) (Lemma 2.1 (shifting lemma), Theorem 3.1 (balls) and Corollary 3.2 (axis-parallel blocks); the local count here uses the ceiling of ℓ times the square root of d, which the printed exponent omits).
