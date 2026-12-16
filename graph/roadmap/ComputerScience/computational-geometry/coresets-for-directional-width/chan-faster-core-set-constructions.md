# Chan's faster ε-kernel constructions

An ε-kernel of the optimal order of size O(ε^(-(d-1)/2)) for n points in fixed dimension d can be computed in O(n + ε^(-(d-3/2))) time, and an ε-kernel of an insertion-only stream can be maintained in one pass with space that depends on ε and d but not on the length of the stream.

**Theorem (Chan, 2006).** Fix an integer $d \ge 2$; constants in $O(\cdot)$ depend only on $d$. For a nonempty finite $P \subset \mathbb{R}^d$ and $0 < \varepsilon < 1$, an *$\varepsilon$-kernel* of $P$ is a subset $Q \subseteq P$ with $\omega(u, Q) \ge (1 - \varepsilon)\,\omega(u, P)$ for all $u \in \mathbb{R}^d$, where $\omega(u, P) = \max_{p, q \in P} \langle u, p - q \rangle$, as in the Agarwal–Har-Peled–Varadarajan theorem. The model is the real RAM with unit-cost arithmetic, comparisons, square roots and the floor function. (i) For every $0 < \varepsilon < 1$ and every nonempty set of $n$ points in $\mathbb{R}^d$, an $\varepsilon$-kernel of size $O(\varepsilon^{-(d-1)/2})$ can be computed deterministically in

$$
O\bigl(n + \varepsilon^{-(d - 3/2)}\bigr)
$$

time. (ii) For every $0 < \varepsilon \le 1/2$ there is a deterministic one-pass algorithm that reads an insertion-only stream $p_1, p_2, \ldots$ of points of $\mathbb{R}^d$ and, after each prefix, holds an $\varepsilon$-kernel of that prefix (a subset of the points read), storing $O\bigl((\varepsilon^{-1} \log(1/\varepsilon))^{d-1}\bigr)$ points and reals and spending $O(1)$ amortized time per point. If required, a kernel of size $O(\varepsilon^{-(d-1)/2})$ of the held set can then be extracted with (i).

## Expansion

Proof roadmap. It suffices to obtain the one-sided bound $\max_{q \in Q} \langle u, q \rangle \ge \max_{p \in P} \langle u, p \rangle - \varepsilon\,\omega(u, P)$ for all $u$: applied to $u$ and $-u$ it gives a $2\varepsilon$-kernel. For (i), normalize with the Barequet–Har-Peled box and an invertible linear map so that $P \subseteq [-1, 1]^d$ and $\omega(u, P) \ge 2\alpha_d$ for unit $u$; round each $p$ to a point $p'$ of an $\varepsilon$-grid; let $\Gamma$ be the points of a $\sqrt{\varepsilon}$-grid on the boundary of $[-2, 2]^d$, and for each $\gamma \in \Gamma$ keep the $p \in P$ whose rounded point $p'$ is nearest to $\gamma$. An angle argument shows that the kept set, of size $|\Gamma| = O(\varepsilon^{-(d-1)/2})$, is an $O(\varepsilon)$-kernel. The new ingredient is computing all these nearest neighbours at once with $2d$ discrete Voronoi diagrams on grids (nearest input site to every grid point), obtained from a discrete upper-envelope computation in time linear in the grid size plus the number of sites, which yields the stated time; rescaling $\varepsilon$ finishes (i). For (ii) the stream algorithm keeps a sequence of reference points whose norms at least double, maintains a kernel of each block of points inserted between doublings, keeps only the last $\lceil \log_2(1/\varepsilon) \rceil$ blocks explicitly and projects older kernel points to a hyperplane, where a kernel is maintained recursively in dimension $d - 1$; the projection errors form a geometric series bounded by $O(\varepsilon)\,\omega(u, P)$.

Key unstated prerequisites needed before this node is ready for formalization:

- $\varepsilon$-kernels for directional width and the one-sided reformulation
- Normalization to fat position by an approximate bounding box and an invertible linear map
- Discrete upper envelopes and discrete Voronoi diagrams on grids computed in time linear in the grid size
- Insertion-only data-stream model (one pass, space counted in stored points and reals) and the doubling-block technique

## Depends on

- [Agarwal–Har-Peled–Varadarajan ε-kernels for extent measures](agarwal-har-peled-varadarajan-epsilon-kernels.md)
- [Coreset for directional width](coreset-for-directional-width.md)

## Proof depends on

- [Agarwal–Har-Peled–Varadarajan ε-kernels for extent measures](agarwal-har-peled-varadarajan-epsilon-kernels.md)
- [Coreset for directional width](coreset-for-directional-width.md)

## Sources

- T. M. Chan, "Faster core-set constructions and data-stream algorithms in fixed dimensions", *Computational Geometry: Theory and Applications* 35(1–2) (2006), 20–35, [https://doi.org/10.1016/j.comgeo.2005.10.002](https://doi.org/10.1016/j.comgeo.2005.10.002) (Theorem 2.6 and Corollary 2.2 for (i); Theorem 3.4 and Section 3.4 for (ii); Observation 1.4 for the one-sided reduction; checked against the author's 2005 manuscript).
