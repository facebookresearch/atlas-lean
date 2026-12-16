# Agarwal–Har-Peled–Varadarajan ε-kernels for extent measures

Every nonempty finite point set in fixed dimension d has a subset of size O(ε^(-(d-1)/2)) that keeps a (1 - ε) fraction of its width in every direction, computable in linear time for fixed ε; this approximates diameter, width and other faithful measures, and one fixed subset works for moving points at all times.

**Theorem (Agarwal, Har-Peled and Varadarajan, 2004).** Fix an integer $d \ge 2$; constants hidden in $O(\cdot)$ depend only on $d$ unless stated otherwise. For a nonempty finite set $P \subset \mathbb{R}^d$ and $u \in \mathbb{R}^d$ let $\omega(u, P) = \max_{p \in P} \langle u, p \rangle - \min_{p \in P} \langle u, p \rangle$. For $0 < \varepsilon < 1$, a subset $Q \subseteq P$ is an *$\varepsilon$-kernel* of $P$ if $\omega(u, Q) \ge (1 - \varepsilon)\,\omega(u, P)$ for every $u \in \mathbb{R}^d$ (equivalently for every unit vector $u$, as both sides are positively homogeneous in $u$). Running times are in the real RAM with unit-cost arithmetic operations, comparisons and square roots.

(i) For every $0 < \varepsilon < 1$ and every nonempty set $P$ of $n$ points in $\mathbb{R}^d$ (in any position, including sets contained in a hyperplane), an $\varepsilon$-kernel of $P$ of size $O(\varepsilon^{-(d-1)})$ can be computed deterministically in $O(n + \varepsilon^{-(d-1)})$ time, and one of size $O(\varepsilon^{-(d-1)/2})$ in $O(n + \varepsilon^{-3(d-1)/2})$ time.

(ii) Call $\mu$, a map from nonempty finite subsets of $\mathbb{R}^d$ to $[0, \infty)$, *faithful* if there is a constant $c > 0$ such that $(1 - c\varepsilon)\,\mu(P) \le \mu(Q) \le \mu(P)$ whenever $0 < \varepsilon < 1$ and $Q$ is an $\varepsilon$-kernel of $P$. The diameter $\max_{\|u\| = 1} \omega(u, P)$ and the width $\min_{\|u\| = 1} \omega(u, P)$ are faithful with $c = 1$. If a faithful $\mu$ can be evaluated exactly on any $m$ points in $O(m^{a})$ time for a constant $a \ge 1$, then for every $0 < \varepsilon < 1$ a number $\tilde\mu$ with $(1 - \varepsilon)\,\mu(P) \le \tilde\mu \le \mu(P)$ can be computed in $O(n + f(\varepsilon))$ time, where $f(\varepsilon) = \min\{\varepsilon^{-a(d-1)},\ \varepsilon^{-3(d-1)/2} + \varepsilon^{-a(d-1)/2}\}$ and the constant depends on $d$, $c$ and $a$.

(iii) Let $p_i(t) = a_i + b_i t$ with $a_i, b_i \in \mathbb{R}^d$ for $1 \le i \le n$, and write $P(t) = \{p_i(t)\}$. An index set $Q \subseteq \{1, \dots, n\}$ is an *$\varepsilon$-kernel of the moving set* if $\omega(u, \{p_i(t)\}_{i \in Q}) \ge (1 - \varepsilon)\,\omega(u, P(t))$ for every $u \in \mathbb{R}^d$ and every $t \in \mathbb{R}$, so one fixed $Q$ serves all times. For $0 < \varepsilon < 1$ such a $Q$ of size $O(\varepsilon^{-(2d-1)})$ can be computed in $O(n + \varepsilon^{-(2d-1)})$ time, and one of size $O(\varepsilon^{-(d-1/2)})$ in $O(n + \varepsilon^{-3(d-1/2)})$ time. If instead every coordinate of every $p_i$ is a polynomial in $t$ of degree at most $r$, for a fixed integer $r \ge 2$, a kernel of size $O(\varepsilon^{-d})$ can be computed in $O(n + \varepsilon^{-3((r+1)d-1)/2})$ time (constants now also depend on $r$).

## Expansion

Reduction to a full-dimensional, fat set. If $|P| = 1$ take $Q = P$. Otherwise let $k \ge 1$ be the dimension of the affine hull of $P$ and choose affinely independent $p_0, \dots, p_k \in P$ (Gaussian elimination, $O(n)$ time for fixed $d$); affine coordinates give a bijection $A$ of the hull onto $\mathbb{R}^k$. For every $u$ the map $p \mapsto \langle u, p \rangle$ restricted to the hull equals $\langle z, A(p) \rangle$ plus a constant for some $z \in \mathbb{R}^k$, and every $z$ arises this way, so $Q$ is an $\varepsilon$-kernel of $P$ exactly when $A(Q)$ is one of $A(P)$; for $k = 1$ the two extreme points form a $0$-kernel. So assume $P$ spans $\mathbb{R}^d$. The Barequet–Har-Peled bounding-box algorithm computes in $O(n)$ time homothetic boxes $B' \subseteq \operatorname{conv} P \subseteq B$ with ratio bounded by a constant $a_d$; an invertible affine map $T$ sends $B$ to $[-1, 1]^d$, after which $\operatorname{conv} T(P)$ contains a cube of side $2\alpha_d$ and $\omega(u, T(P)) \ge 2\alpha_d \|u\|$. Kernels are invariant under invertible affine maps, because $\omega(z, T(P)) = \omega(M^{\top} z, P)$ for the linear part $M$ of $T$. For the first bound, snap to a grid of side proportional to $\varepsilon$ and keep the lowest and highest point in each grid column, giving $O(\varepsilon^{-(d-1)})$ points. For the second, compute an $(\varepsilon/2)$-kernel $Q_0$ of size $O(\varepsilon^{-(d-1)})$, place a set $I$ of $O(\varepsilon^{-(d-1)/2})$ points on a sphere of radius about $\sqrt{d} + 1$ around the origin such that every point of the sphere is within $O(\sqrt{\varepsilon})$ of $I$, and keep for each $y \in I$ its nearest point in $Q_0$ (brute force, $O(|I|\,|Q_0|)$ time); an angle argument in the style of Bronshteyn and Ivanov, using fatness, shows the kept points form an $O(\varepsilon)$-kernel, and rescaling $\varepsilon$ gives (i).

For (ii), diameter and width are the maximum and minimum of $\omega(u, \cdot)$ over unit vectors, so the kernel inequality and $Q \subseteq P$ give $c = 1$; in general compute an $\varepsilon'$-kernel with $\varepsilon' = \min\{\varepsilon/c, 1/2\}$ and evaluate $\mu$ exactly on it, using either bound of (i). For (iii), $\langle p_i(t), (v, 1) \rangle$ for $v \in \mathbb{R}^{d-1}$ is a polynomial in $(v, t)$ with $2d - 1$ non-constant monomials (degree-$r$ motion gives $(r+1)d - 1$), so the extents $\omega(\cdot, P(t))$ are extents of a family of functions that becomes linear after this linearization; kernels of families of linear functions are point kernels in the dual space, which pull back to kernels of the moving set, and directions with last coordinate zero follow by continuity. The degree-$r$ bound uses in addition a decomposition of the parameter space into $O(\varepsilon^{-d})$ cells on each of which two functions form a kernel.

Key unstated prerequisites needed before this node is ready for formalization:

- Directional width, $\varepsilon$-kernels, and their invariance under invertible affine maps and under restriction to the affine hull
- The Barequet–Har-Peled linear-time approximate bounding box, giving fat position
- Grid-column kernels and the nearest-point construction on a sphere (Bronshteyn–Ivanov type angle estimate)
- Linearization of polynomial families and point–hyperplane duality for kernels of linear functions

## Depends on

- [Coreset for directional width](coreset-for-directional-width.md)

## Proof depends on

- [Coreset for directional width](coreset-for-directional-width.md)
- [Coresets for directional width of size O(1/ε^d)](coresets-for-directional-width-of-size-o-1-epsilon-d.md)
- [Coresets for directional width compose](coresets-for-directional-width-compose.md)

## Sources

- P. K. Agarwal, S. Har-Peled and K. R. Varadarajan, "Approximating extent measures of points", *Journal of the ACM* 51(4) (2004), 606–635, [https://doi.org/10.1145/1008731.1008736](https://doi.org/10.1145/1008731.1008736) (Lemmas 3.1–3.2 and Theorem 3.7 for (i); Section 6.1 and Theorem 6.1 for faithful measures; Theorems 6.3 and 6.4 for moving points).
