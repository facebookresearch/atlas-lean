# Arora–Mitchell theorem: polynomial-time approximation scheme for Euclidean TSP

In contrast to general metric TSP (which is APX-hard), the Traveling Salesperson Problem in fixed-dimensional Euclidean space $\mathbb{R}^d$ admits a $(1 + \varepsilon)$-approximation in polynomial time for every fixed $\varepsilon > 0$.

**Theorem (Arora, 1998; Mitchell, 1999).** Let $d \ge 2$ be a fixed dimension and let $\varepsilon > 0$. Given $n$ points $P \subset \mathbb{R}^d$ with Euclidean distances, there exists a polynomial-time approximation scheme computing a tour of length at most $(1 + \varepsilon) \cdot \mathrm{OPT}(P)$:

- In $\mathbb{R}^2$, Arora's randomized algorithm runs in time $O\!\left(n (\log n)^{O(1/\varepsilon)}\right)$ (derandomizable in time $n^{O(1/\varepsilon)}$), and Mitchell's deterministic guillotine-subdivision algorithm runs in time $n^{O(1/\varepsilon)}$.
- In any fixed dimension $d \ge 2$, Arora's algorithm runs in time $n (\log n)^{(O(\sqrt{d}/\varepsilon))^{d-1}}$.

The same structure theorem also yields PTASes for Euclidean Steiner Tree, $k$-TSP, and minimum-cost perfect matching.

## Depends on

- [Metric cost function](is-metric-cost.md)
- [Tour of a vertex list](is-tour.md)

## Proof depends on

- [Metric cost function](is-metric-cost.md)
- [Tour of a vertex list](is-tour.md)

## Expansion

Formalize shifted hierarchical quadtrees (or $2^d$-trees) over perturbed integer-grid point sets in $\mathbb{R}^d$, $m$-regular portal sets on cell boundaries, and $(m, r)$-light portal-respecting tours. Prove Arora's Structure Theorem: under a uniformly random quadtree shift, with probability at least $1/2$ there exists an $(m, r)$-light tour (crossing each cell facet at most $r = O((\sqrt{d}/\varepsilon)^{d-1})$ times, only at $m = O(\sqrt{d} \log n / \varepsilon)^{d-1}$ portals) of length at most $(1 + \varepsilon)\mathrm{OPT}$ (via the patching lemma bounding rerouting cost across grid lines). Combine with bottom-up dynamic programming over the quadtree to find the optimal $(m, r)$-light tour in $n (\log n)^{O((\sqrt{d}/\varepsilon)^{d-1})}$ time.

## Sources

- S. Arora, "Polynomial time approximation schemes for Euclidean traveling salesman and other geometric problems", *Journal of the ACM* 45(5) (1998), 753–782 (conference version: *FOCS 1996*, 2–11).
- J. S. B. Mitchell, "Guillotine subdivisions approximate polygonal subdivisions: a simple polynomial-time approximation scheme for geometric TSP, $k$-MST, and related problems", *SIAM Journal on Computing* 28(4) (1999), 1298–1309.
