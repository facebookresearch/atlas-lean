# Bădoiu–Clarkson optimal core-sets for balls

Every nonempty finite point set in Euclidean space has a subset of at most ⌈1/ε⌉ points whose minimum-enclosing-ball centre is within (1 + ε) times the optimal radius of every point, and a variant relative to the subset's own radius; vertex sets of regular simplices show that ⌈1/ε⌉ cannot be lowered.

**Theorem (Bădoiu and Clarkson, 2008).** For a nonempty finite $S \subset \mathbb{R}^d$ let $c_S$ and $r_S$ be the centre and radius of its unique minimum enclosing closed ball ($r_S = 0$ exactly when $|S| = 1$). Let $d \ge 1$, $0 < \varepsilon < 1$ and let $P \subset \mathbb{R}^d$ be nonempty and finite.

(i) There is a nonempty $S \subseteq P$ with $|S| \le \lceil 1/\varepsilon \rceil$ such that $\|p - c_S\| \le (1 + \varepsilon)\, r_P$ for every $p \in P$.

(ii) There is a nonempty $S \subseteq P$ with $|S| \le \lceil 1/\varepsilon \rceil$ such that $\|p - c_S\| \le r_S / (1 - \varepsilon)$ for every $p \in P$.

(iii) Let $N = \lceil 1/\varepsilon \rceil$ (so $N \ge 2$) and let $P$ be the vertex set of a regular simplex with $N$ vertices, which exists in $\mathbb{R}^d$ whenever $d \ge N - 1$. Then no proper subset of $P$ has the property in (i), so the bound $\lceil 1/\varepsilon \rceil$ in (i) is attained. If moreover $1/\varepsilon$ is an integer, no proper subset of $P$ has the property in (ii).

## Expansion

Upper bounds. If $|P| \le k := \lceil 1/\varepsilon \rceil$ take $S = P$. Otherwise start from any $S$ with $|S| = k$ and repeat: let $a \in P$ be farthest from $c_S$; among the $k$-point subsets $F$ of $S \cup \{a\}$ take one with largest $r_F$; stop if $r_F \le r_S$, else set $S := F$. Two facts drive the analysis. First, every closed halfspace containing $c_S$ contains a point of $S$ at distance $r_S$ from $c_S$, so every point $q$ has a point of $S$ at distance at least $\sqrt{r_S^2 + \|q - c_S\|^2}$. Second, by tightness of the Löwner–John ellipsoid bound for simplices, every $j$-simplex $T$ has a facet $F$ with $r_F^2 \ge (1 - 1/j^2)\, r_T^2$; since the minimum enclosing ball of $S \cup \{a\}$ is that of an affinely independent subset, some $k$-point $F \subseteq S \cup \{a\}$ has $r_F^2 \ge (1 - 1/k^2)\, r_{S \cup \{a\}}^2$. If $\|a - c_S\| > (1 + \varepsilon) r_P$, the first fact applied to $c_P$ gives $r_S^2 < (1 - \varepsilon^2) r_P^2$, applied to $c_{S \cup \{a\}}$ it gives $r_{S \cup \{a\}}/r_S \ge (D/r_S + r_S/D)/2$ with $D = (1 + \varepsilon) r_P$, and with the second fact these force $r_F > r_S$. Hence when the procedure stops every point is within $(1 + \varepsilon) r_P$ of $c_S$. It does stop because $r_S$ strictly increases and takes finitely many values; the source gives no bound on the number of exchanges for (i), so (i) is an existence statement. For (ii) the same procedure with threshold $r_S/(1 - \varepsilon)$ increases $r_S$ by a factor at least $\sqrt{1 + \varepsilon^3}$ per exchange; starting from a set containing a point and its farthest point gives $r_S \ge r_P/2$, and $r_S \le r_P$ always, so $O(\varepsilon^{-3})$ exchanges suffice.

Lower bounds. Realize the simplex as $e_1, \dots, e_N \in \mathbb{R}^N$ (inside a hyperplane, hence in $\mathbb{R}^{N-1}$). Any $j$ of its vertices form a regular simplex, so their minimum enclosing ball is centred at their centroid with $r^2 = 1 - 1/j$, and an omitted vertex is at squared distance $1 + 1/j$ from that centroid; also $r_P^2 = 1 - 1/N$. For a proper subset with $j \le N - 1$ points the ratio of distance to $r_P$ is $\sqrt{(1 + 1/j)/(1 - 1/N)} \ge N/(N - 1) > 1 + \varepsilon$, because $N - 1 < 1/\varepsilon$; this proves the first claim. For (ii) with $\varepsilon = 1/N$: if $j = 1$ then $r_S = 0$ while another vertex is at positive distance; if $2 \le j \le N - 1$ the ratio to $r_S$ is $\sqrt{(j+1)/(j-1)} \ge \sqrt{N/(N-2)}$, which exceeds $N/(N - 1) = 1/(1 - \varepsilon)$ because $(N - 1)^2 > N(N - 2)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Existence and uniqueness of the minimum enclosing ball in $\mathbb{R}^d$, and the halfspace lemma for its touching points
- The Löwner–John ellipsoid ratio $1/j$ for a $j$-simplex and the resulting large-facet lemma
- Circumradius and centroid computations for regular simplices

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bădoiu and K. L. Clarkson, "Optimal core-sets for balls", *Computational Geometry: Theory and Applications* 40(1) (2008), 14–22, [https://doi.org/10.1016/j.comgeo.2007.04.002](https://doi.org/10.1016/j.comgeo.2007.04.002) (Section 3, optimal core-set theorem, for (i); Section 4, alternate definition, for (ii); Section 2, regular-simplex lower bound, for (iii); checked against the authors' 2006 manuscript).
