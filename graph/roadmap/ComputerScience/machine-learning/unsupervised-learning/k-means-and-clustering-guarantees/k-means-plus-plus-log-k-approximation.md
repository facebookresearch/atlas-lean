# k-means++ seeding is O(log k)-competitive

Seeding k-means by sampling each new center with probability proportional to the squared distance to the nearest chosen center gives expected cost within $8(\ln k+2)$ of optimal, an $O(1+\log k)$ guarantee.

**Theorem (Arthur–Vassilvitskii).** Let $\mathcal X\subset\mathbb R^d$ be a nonempty finite multiset of points and $k\ge1$. For a finite set of centers $C$ let $\phi(C)=\sum_{x\in\mathcal X}\min_{c\in C}\|x-c\|^2$ and $\phi_{\mathrm{OPT}}=\min_{|C|\le k}\phi(C)$. Let $C$ be produced by $D^2$ seeding: choose the first center uniformly at random from $\mathcal X$, and while fewer than $k$ centers are chosen and some point has positive distance to the chosen centers, choose the next center $x\in\mathcal X$ with probability

$$
\frac{D(x)^2}{\sum_{y\in\mathcal X}D(y)^2},
$$

where $D(x)$ is the distance from $x$ to the nearest center already chosen; if all distances are zero, stop with fewer than $k$ centers (which already have cost $0$). Then

$$
\mathbb E\,\phi(C)\le 8(\ln k+2)\,\phi_{\mathrm{OPT}},
$$

so $D^2$ seeding is $O(1+\log k)$-competitive in expectation, and $O(\log k)$-competitive for $k\ge2$. The bound is tight up to constants: there are inputs on which $D^2$ seeding has expected cost $\Omega(\log k)\,\phi_{\mathrm{OPT}}$. Since subsequent Lloyd iterations do not increase the cost (the existing monotonicity result for k-means runs), the k-means++ algorithm inherits the same guarantee.

## Expansion

Show that a uniformly chosen center for an optimal cluster costs at most twice that cluster's optimal cost in expectation (a variance identity), and that a $D^2$-chosen point in a not-yet-covered optimal cluster costs at most $8$ times the optimum for that cluster. Then prove by induction on the number of uncovered clusters and remaining centers a potential bound of the form $(\phi(\text{covered})+8\phi_{\mathrm{OPT}}(\text{uncovered}))(1+H_t)$ plus a wasted-centers term, where $H_t$ is the harmonic number; this yields $8(\ln k+2)$. The lower bound is an explicit simplex construction. The final transfer to k-means++ cites the existing monotonicity result rather than reproving it.

## Depends on

- [The k-means cost](../k-means-clustering/cost.md)

## Proof depends on

- [The k-means cost](../k-means-clustering/cost.md)
- [The cost never increases along a run of Lloyd's algorithm](../k-means-clustering/antitone.md)

## Sources

- D. Arthur and S. Vassilvitskii, *k-means++: the advantages of careful seeding*, Proceedings of the 18th Annual ACM-SIAM Symposium on Discrete Algorithms (2007), Theorems 3.1 and 5.1. [https://dl.acm.org/doi/10.5555/1283383.1283494](https://dl.acm.org/doi/10.5555/1283383.1283494)
