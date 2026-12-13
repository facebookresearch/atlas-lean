# Greedy Euclidean spanners have bounded degree and constant lightness

The greedy spanner of a point set in fixed dimension has bounded maximum degree and total weight within a constant factor of the Euclidean minimum spanning tree.

**Theorem (greedy spanner bounds: Chandra, Das, Narasimhan and Soares; Das, Narasimhan and Salowe; complete proofs in Narasimhan and Smid, 2007).** Let $d \ge 2$ be fixed. For a finite set $P \subset \mathbb{R}^d$ with $|P| \ge 2$ and a real $t > 1$, the *greedy $t$-spanner* is obtained by considering the pairs $\{p, q\}$ of distinct points of $P$ in nondecreasing order of $\|p - q\|$ (ties broken by any fixed rule) and adding the edge $pq$ to the current graph $G$ unless $G$ already contains a $p$–$q$ path of length at most $t\|p - q\|$. It is a $t$-spanner of $P$; its maximum degree is at most a constant $c_1(d, t)$; and its total edge length is at most $c_2(d, t)$ times the length of a Euclidean minimum spanning tree of $P$. For $t = 1 + \varepsilon$ with $0 < \varepsilon \le 1$ one may take $c_1(d, 1 + \varepsilon) = O(\varepsilon^{1-d})$, so the greedy spanner has $O(\varepsilon^{1-d}|P|)$ edges, and $c_2(d, 1 + \varepsilon) = O(\varepsilon^{-2d})$; the sharp dependence $O(\varepsilon^{-d} \log(1/\varepsilon))$ of the lightness on $\varepsilon$ is Le and Solomon's theorem.

## Expansion

The spanner property is immediate from the construction. Every edge $e$ and every other path $\pi$ of the final graph between its endpoints satisfy $t\,w(e) < w(\pi)$. For the degree bound, if $pq$ and $pr$ are edges with $\|pq\| \le \|pr\|$ and the angle $\angle qpr$ is below a threshold $\theta(t) > 0$ (of order $\varepsilon$ for $t = 1 + \varepsilon$), then when $pr$ was examined the path consisting of $pq$ followed by a $t$-path from $q$ to $r$ (already present, since $\|qr\| < \|pr\|$) had length at most $t\|pr\|$, so $pr$ was not added; covering the sphere of directions by $O(\theta^{1-d})$ cones of angle $\theta$ bounds the degree. The weight bound charges the edges, grouped by length scale, to the minimum spanning tree through the leapfrog (or isolation) property of the greedy spanner; the book gives the first complete proof of constant lightness, with dependence $O(\varepsilon^{-2d})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Geometric t-spanners and the path-greedy construction
- Packing of directions into cones of small angle
- The leapfrog and isolation properties of the greedy spanner and their relation to minimum spanning trees

## Depends on

- [Geometric spanner](../geometric-spanner.md)
- [Le–Solomon truly optimal Euclidean spanners](le-solomon-truly-optimal-euclidean-spanners.md)

## Proof depends on

- [Geometric spanner](../geometric-spanner.md)
- [Le–Solomon truly optimal Euclidean spanners](le-solomon-truly-optimal-euclidean-spanners.md)

## Sources

- G. Narasimhan and M. Smid, "Geometric Spanner Networks", Cambridge University Press, 2007, [https://doi.org/10.1017/cbo9780511546884](https://doi.org/10.1017/cbo9780511546884) (Lemma 14.2.2 (degree of the greedy spanner) and the chapter proving its constant lightness).
