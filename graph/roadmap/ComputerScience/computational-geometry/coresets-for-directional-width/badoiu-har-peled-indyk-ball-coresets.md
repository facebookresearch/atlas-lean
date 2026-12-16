# Bădoiu–Har-Peled–Indyk (1+ε)-approximate k-center via core-sets

For fixed k and ε, a (1 + ε)-approximate Euclidean k-center clustering of n points in R^d can be computed deterministically in time linear in nd, by guessing the clusters of farthest points and using minimum enclosing balls of core-sets whose size does not depend on n or d.

**Theorem (Bădoiu, Har-Peled and Indyk, 2002).** For a nonempty finite $P \subset \mathbb{R}^d$ and an integer $k \ge 1$ let $r_k(P) = \min \{\max_{p \in P} \min_{c \in C} \|p - c\| : C \subset \mathbb{R}^d,\ 1 \le |C| \le k\}$ (the minimum is attained), and for nonempty finite $S$ let $c_S, r_S$ be the centre and radius of its minimum enclosing ball.

There is a deterministic algorithm that, given $n \ge 1$ points $P \subset \mathbb{R}^d$, an integer $k \ge 1$ and $0 < \varepsilon < 1$, outputs $C \subset \mathbb{R}^d$ with $1 \le |C| \le k$ and $\max_{p \in P} \min_{c \in C} \|p - c\| \le (1 + \varepsilon)\, r_k(P)$, using $2^{O(k \log(2k)/\varepsilon^2)} \cdot dn$ arithmetic operations and comparisons on reals (real RAM), where the constant in $O(\cdot)$ is absolute. For $k \ge 2$ this is the source's bound $2^{O((k \log k)/\varepsilon^2)} dn$; the factor $\log(2k)$ only keeps the case $k = 1$ meaningful.

## Expansion

Core-set lemma (the minimum-enclosing-ball ingredient; its size bound is weaker than the optimal core-sets of Bădoiu and Clarkson and is used here only inside the clustering proof): for $0 < \varepsilon < 1$ every such $P$ has a nonempty $S \subseteq P$ with $|S| \le 2 + 64/\varepsilon^2$ and $\|p - c_S\| \le (1 + \varepsilon)\, r_S$ for all $p \in P$. If $P$ is a single point take $S = P$. Otherwise let $x \in P$ be arbitrary, $y$ a point farthest from it, $\Delta$ the diameter of $P$, and $S_0 = \{x, y\}$, so $r_0 \ge \|x - y\|/2 \ge \Delta/4 > 0$. While some $p \in P$ has $\|p - c_i\| > (1 + \varepsilon) r_i$, add it. Progress claim: $r_{i+1} \ge (1 + \varepsilon^2/16) r_i$. If $\|c_{i+1} - c_i\| < (\varepsilon/2) r_i$, then $r_{i+1} \ge \|p - c_{i+1}\| \ge (1 + \varepsilon/2) r_i$. Otherwise the closed halfspace bounded by the hyperplane through $c_i$ orthogonal to $c_{i+1} - c_i$ and not containing $c_{i+1}$ contains a point $x' \in S_i$ with $\|x' - c_i\| = r_i$ (every closed halfspace containing the centre of a minimum enclosing ball contains a touching point), so $r_{i+1}^2 \ge \|x' - c_{i+1}\|^2 \ge r_i^2 + \|c_{i+1} - c_i\|^2 \ge (1 + \varepsilon^2/4) r_i^2$. Each step thus raises the radius by at least $\varepsilon^2 r_0/16 \ge \varepsilon^2 \Delta/64$, while $r_i \le r_P \le \Delta$, so there are at most $64/\varepsilon^2$ additions.

Clustering. Fix an optimal clustering $P_1, \dots, P_k$ with radius $r^* = r_k(P)$. Maintain sets $S_1, \dots, S_k$, initially empty, with exact centres $c_j = c_{S_j}$ of the nonempty ones. In each step take a point $p$ farthest from the current centres (any point at the start), guess $j \in \{1, \dots, k\}$ and add $p$ to $S_j$; after each step record the current centres. Under the correct guesses ($S_j \subseteq P_j$), as long as the farthest distance exceeds $(1 + \varepsilon) r^*$ the new point is farther than $(1 + \varepsilon) r^* \ge (1 + \varepsilon) r_{S_j}$ from $c_j$. So the second point of a cluster makes $r_{S_j} > r^*/2$ (if $r^* = 0$ a cluster never receives a second point), each later point multiplies $r_{S_j}$ by at least $1 + \varepsilon^2/16$ by the progress claim, and $r_{S_j} \le r^*$; hence after $L = k(2 + \lceil 23/\varepsilon^2 \rceil)$ steps some recorded centre set has radius at most $(1 + \varepsilon) r^*$. Enumerate all $k^L = 2^{O(k \log(2k)/\varepsilon^2)}$ guess sequences, evaluate every recorded centre set in $O(nkd)$ time and output the best. The minimum enclosing ball of a set of $m = O(\varepsilon^{-2})$ points in $\mathbb{R}^d$ is computed exactly as the smallest enclosing circumball (within the affine hull) of an affinely independent subset whose circumcentre lies in its convex hull, using Gram matrices, in $2^{O(m)} d$ operations without square roots (squared distances suffice). The source computes these small balls approximately by convex programming; the exact enumeration keeps the same bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Minimum enclosing balls in $\mathbb{R}^d$: uniqueness, the touching-point halfspace lemma, and exact computation via circumcentres of affinely independent subsets
- The farthest-point progress inequality $r_{i+1} \ge (1 + \varepsilon^2/16)\, r_i$ (core-set lemma)
- Exhaustive guessing of cluster labels and the counting bound $k^{L}$ on guess sequences

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bădoiu, S. Har-Peled and P. Indyk, "Approximate clustering via core-sets", *Proceedings of the 34th ACM Symposium on Theory of Computing* (STOC 2002), 250–257, [https://doi.org/10.1145/509907.509947](https://doi.org/10.1145/509907.509947) (Section 2: the minimum-enclosing-ball core-set lemma and its proof, and the k-center theorems obtained by guessing cluster labels; checked against the authors' 2002 manuscript).
