# Spaces of closed subgroups

- [Chabauty topology on closed subgroups](chabauty-topology.md)
- [Kourovka Problem 8.61 (Protasov's question on Chabauty spaces)](chabauty-space-connected-of-real-subgrou.md)
- [A locally compact group containing ℝ with disconnected Chabauty space](chabauty-space-connected-of-real-subgrou-2.md)
- [Kourovka Problem 9.46 (closed-subgroup spaces as k-spaces)](closed-subgroup-space-is-kspace.md)
- [The space of closed subgroups of a second-countable locally compact group is a k-space](closed-subgroup-space-is-kspace-holds.md)
- [Dyadic space](is-dyadic.md)
- [Kourovka Problem 9.49 for profinite and abelian compact groups](closed-subgroup-space-not-dyadic.md)
- [Closed-subgroup spaces of large profinite or abelian compact groups are not dyadic](closed-subgroup-space-not-dyadic-holds.md)
- [Vietoris topology on closed subgroups](vietoris-topology.md)
- [Kourovka Problem 8.63 (σ-compact spaces of closed subgroups)](sigma-compact-subgroup-space-countable-n.md)
- [Locally compact groups with σ-compact closed-subgroup space have countably many closed non-compact subgroups](sigma-compact-subgroup-space-countable-n-2.md)

## When closed subgroups converge to a lattice

Let $X$ be the space of closed additive subgroups of $\mathbb R^n$, with $n\geq 1$ and the usual Euclidean topology on $\mathbb R^n$. For the [Chabauty topology](chabauty-topology.md), a sequence $H_i$ converges to $H$ exactly when both tests hold:

1. For every $x\in H$ one can choose $x_i\in H_i$ for **every** $i$ so that $x_i\to x$.
2. For **every subsequence** with strictly increasing indices $i_j$, if $y_j\in H_{i_j}$ and $y_j\to y$ in $\mathbb R^n$, then $y\in H$.

The first test is the open-set hit condition: every ball about $x$ must eventually meet $H_i$. Choosing points in successively smaller balls gives the required sequence (use $0$ for any initial terms). The second is the compact-set miss condition. If a compact set disjoint from $H$ is hit infinitely often, points chosen at those indices have a subsequence converging in that set. Conversely, a sequence converging to a point outside $H$ eventually lies in a closed ball disjoint from $H$, and that ball is compact. Thus points escaping every bounded set cause no obstruction. The topology on $X$ is metrisable, so these tests also suffice to check continuity. In particular, if $g_i\to g$ in $\mathrm{GL}_n(\mathbb R)$ and $H_i\to H$, then $g_iH_i\to gH$: apply $g_i$ to the approximants in the first test and $g_{i_j}^{-1}$ to the convergent points in the second.

A **full lattice** is the integer span of a real basis. The full lattices form an open subset of $X$. In fact, suppose $H_i\to L=B\mathbb Z^n$, writing the basis as the columns of $B$. Approximate each column by a vector in $H_i$. The resulting matrices $B_i$ tend to $B$ and are eventually invertible. This only proves $B_i\mathbb Z^n\subseteq H_i$. To see that there are no extra elements, change coordinates: $D_i=B_i^{-1}H_i\to\mathbb Z^n$, and $D_i$ contains $\mathbb Z^n$.

Every proper additive supergroup of $\mathbb Z^n$ meets the compact shell

$$
K=\{x\in\mathbb R^n:1/4\leq\lVert x\rVert_\infty\leq 1/2\}.
$$

Indeed, subtract a nearest integer in each coordinate of a nonintegral element. The remainder has sup norm $s$ with $0<s\leq 1/2$. If $s<1/4$, take the first positive integer multiple whose norm reaches $1/4$; its norm is still less than $1/2$. But $K$ misses $\mathbb Z^n$, so eventually it misses $D_i$. Hence $H_i=B_i\mathbb Z^n$ eventually, even though the $H_i$ were not assumed discrete. This proves openness and gives convergent bases at every lattice limit.

Consequently the map

$$
\mathrm{GL}_n(\mathbb R)/\mathrm{GL}_n(\mathbb Z)\longrightarrow X,
\qquad B\,\mathrm{GL}_n(\mathbb Z)\longmapsto B\mathbb Z^n
$$

is a homeomorphism onto the full lattices with their subspace topology. Changing an integral basis multiplies $B$ **on the right** by an integral matrix of determinant $\pm1$; these are exactly the identifications. The orbit map is continuous by the action above, hence descends continuously for the quotient topology. Conversely, the bases $B_i\to B$ just constructed give convergence of their cosets, proving continuity of the inverse. There is no covolume or orientation constraint here.

Compactness belongs to $X$, not to its open lattice subset. Every sequence has a subsequence converging to a closed subgroup, but that subgroup need not be a lattice. For instance $k\mathbb Z^n\to\{0\}$: in any fixed ball only zero remains for large $k$. Even covolume one does not suffice in dimension two: $k^{-1}\mathbb Z\times k\mathbb Z\to\mathbb R\times\{0\}$. On bounded sets the second coordinate is eventually zero, while the first coordinate can approximate any real number. Mahler's criterion answers the different question of relative compactness **within** the full lattices: it requires both a uniform upper bound on covolume and a positive uniform lower bound on the shortest nonzero vector length.

## Sources

- F. Paulin, [*Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=285), E.96(2–4, 6–7), pp. 285–286; schème, pp. 303–305. The shell argument above supplies the generation step in (7).
- I. V. Protasov, [*Selective survey on spaces of closed subgroups of topological groups*](https://arxiv.org/pdf/1809.00139), §1.1, pp. 1–2: basis convergence, Mahler's criterion (Theorem 1.1), and compactness of the closed-subgroup space with the hit/miss topology.
- M. R. Bridson, P. de la Harpe and V. Kleptsyn, [*The Chabauty space of closed subgroups of the three-dimensional Heisenberg group*](https://msp.org/pjm/2009/240-1/pjm-v240-n1-p01-p.pdf), introduction after Theorem 1.2, pp. 3–4 (the Euclidean lattice stratum); §3, p. 11, (3-4a,b) (the sequence tests).
