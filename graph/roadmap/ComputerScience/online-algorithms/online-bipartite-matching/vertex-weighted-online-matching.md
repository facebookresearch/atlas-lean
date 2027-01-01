# Aggarwal–Goel–Karande–Mehta: vertex-weighted online bipartite matching

Aggarwal, Goel, Karande and Mehta showed that for online bipartite matching with weights on the offline vertices, a perturbed greedy algorithm, ranking offline vertices by weight times a random discount, is $(1 - 1/e)$-competitive, which is optimal and generalizes RANKING.

**Theorem (Aggarwal–Goel–Karande–Mehta, 2011).** Let $G = (U \cup V, E)$ be a finite bipartite graph in which the offline vertices $u \in U$ have weights $w_u \ge 0$ known in advance. The graph and the arrival order of the online vertices $v \in V$ are fixed in advance by an oblivious adversary; each online vertex reveals its incident edges on arrival and must be matched irrevocably to an unmatched neighbour or left unmatched. The perturbed greedy algorithm draws independent uniform $y_u \in [0, 1]$ for $u \in U$, and matches each arriving $v$ to an unmatched neighbour $u$ maximizing $w_u\bigl(1 - e^{y_u - 1}\bigr)$, breaking ties by a fixed order on $U$ (ties among positive-weight vertices have probability zero), and leaves $v$ unmatched only if all its neighbours are already matched. Then

$$
\mathbb{E}\Bigl[\sum_{u \text{ matched}} w_u\Bigr] \ge \Bigl(1 - \frac{1}{e}\Bigr) \max_{M} \sum_{u \in U(M)} w_u,
$$

where the maximum is over all matchings $M$ of $G$ and $U(M)$ is the set of offline vertices covered by $M$. No randomized online algorithm achieves a better ratio, even for unit weights.

## Expansion

For a zero-weight offline endpoint the charging inequality is automatic, so assume positive weight before dividing by it. A per-vertex argument cannot work: in an instance where a vertex $u$ of tiny positive weight belongs to the optimal matching, the probability that perturbed greedy matches $u$ depends on the other vertices' ranks and is not bounded below by a constant. The analysis instead charges both endpoints of each edge, through a gain split (the randomized primal-dual form given by Devanur, Jain and Kleinberg). With $g(y) = e^{y - 1}$, whenever $v$ is matched to $u$ set $\alpha_u = w_u\, g(y_u)$ and $\beta_v = w_u\bigl(1 - g(y_u)\bigr)$; then the algorithm's weight equals $\sum_u \alpha_u + \sum_v \beta_v$. The key lemma states that for every edge $(u, v) \in E$, $\mathbb{E}[\alpha_u + \beta_v] \ge (1 - 1/e)\, w_u$. To prove it, fix all $y_{u'}$ with $u' \ne u$ and consider the run without $u$: if $v$ is matched there to some $u'$, let $\theta \in [0, 1]$ be the threshold defined by $w_u(1 - g(\theta)) = w_{u'}(1 - g(y_{u'}))$, clamped to $[0, 1]$ (with $\theta = 1$ if $v$ is unmatched in that run). Whenever $y_u \lt \theta$, $u$ is matched in the run with $u$ (so $\alpha_u = w_u g(y_u)$), and for every $y_u$, $\beta_v \ge w_u(1 - g(\theta))$ by a monotonicity property of perturbed greedy; integrating over $y_u \in [0,1]$ gives $\int_0^\theta w_u g(y)\,dy + w_u(1 - g(\theta)) = w_u(1 - 1/e)$. Summing the lemma over the edges of an optimal matching gives the theorem. The optimality clause is the upper-triangular instance of Karp, Vazirani and Vazirani, with unit weights.

Key unstated prerequisites needed before this node is ready for formalization:

- Online bipartite matching against an oblivious adversary, and the RANKING algorithm as the unit-weight special case.
- Monotonicity of perturbed greedy: lowering $y_u$ (raising $u$'s score) can only change $v$'s match to a partner with at least the threshold score.
- The gain-split lemma $\mathbb{E}[\alpha_u + \beta_v] \ge (1 - 1/e)\, w_u$ for every edge, and summation over an optimal matching.
- The $1 - 1/e$ upper bound for randomized online bipartite matching.

## Depends on

- [The RANKING algorithm](../ranking-and-adwords/ranking-algorithm.md)
- [No randomized online matching algorithm beats 1 - 1/e](../ranking-and-adwords/randomized-online-matching-upper-bound.md)

## Proof depends on

- [The RANKING algorithm](../ranking-and-adwords/ranking-algorithm.md)
- [No randomized online matching algorithm beats 1 - 1/e](../ranking-and-adwords/randomized-online-matching-upper-bound.md)

## Sources

- G. Aggarwal, G. Goel, C. Karande and A. Mehta, “Online Vertex-Weighted Bipartite Matching and Single-bid Budgeted Allocations”, *Proceedings of the Twenty-Second Annual ACM-SIAM Symposium on Discrete Algorithms* (2011), 1253–1264, [doi:10.1137/1.9781611973082.95](https://doi.org/10.1137/1.9781611973082.95) (main result as stated in the abstract: the perturbed greedy algorithm is $(1 - 1/e)$-competitive for vertex-weighted online bipartite matching).
- N. R. Devanur, K. Jain and R. D. Kleinberg, “Randomized Primal-Dual Analysis of RANKING for Online Bipartite Matching”, *Proceedings of the Twenty-Fourth Annual ACM-SIAM Symposium on Discrete Algorithms* (2013), 101–107, [doi:10.1137/1.9781611973105.7](https://doi.org/10.1137/1.9781611973105.7) (the gain-split analysis via $\alpha_u$, $\beta_v$ and the per-edge lemma, including the vertex-weighted case).
