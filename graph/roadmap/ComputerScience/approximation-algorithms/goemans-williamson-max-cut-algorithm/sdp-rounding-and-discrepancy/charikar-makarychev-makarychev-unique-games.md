# Charikar–Makarychev–Makarychev near-optimal unique games algorithms

Charikar, Makarychev and Makarychev gave a semidefinite programming algorithm that, on a unique game with $k$ labels in which a $1 - \varepsilon$ fraction of constraints can be satisfied, satisfies a $1 - O(\sqrt{\varepsilon \log k})$ fraction in expectation.

**Theorem (Charikar, Makarychev and Makarychev, 2006).** A *unique game* with $k \ge 2$ labels consists of a finite graph $G = (V, E)$ with $E \ne \emptyset$ and, for each edge $(u, v) \in E$, a permutation $\pi_{uv}$ of $[k] = \{1, \dots, k\}$. A labeling $x \colon V \to [k]$ satisfies the edge $(u,v)$ if $\pi_{uv}(x_u) = x_v$; the value of the game is the largest fraction of edges satisfied by a labeling. There is an absolute constant $c > 0$ and a randomized polynomial-time algorithm such that for every $\varepsilon \in [0, 1]$, on every unique game with $k$ labels of value at least $1 - \varepsilon$, it outputs a labeling whose expected fraction of satisfied edges is at least

$$
1 - c\,\sqrt{\varepsilon \log k} .
$$

(The bound is meaningful when $\varepsilon \log k$ is small; for value $1$ it gives a satisfying labeling.)

## Expansion

The algorithm solves the standard SDP relaxation: one vector $u_{v,a}$ per vertex $v$ and label $a$ with $\sum_a \|u_{v,a}\|^{2} = 1$, orthogonality $\langle u_{v,a}, u_{v,b} \rangle = 0$ for $a \ne b$, nonnegative inner products, $\ell_2^{2}$ triangle inequalities, and objective $\frac{1}{|E|}\sum_{(u,v)} \sum_a \langle u_{u,a}, u_{v,\pi_{uv}(a)} \rangle \ge 1 - \varepsilon$. The rounding is the source's Gaussian-projection algorithm for this regime: it draws a random Gaussian vector and, at each vertex, selects a label according to the projections of the normalized label vectors together with the vector lengths, using the specific thresholds and tie rules defined in the source; it is not an arbitrary normalized argmax. The analysis bounds, for each edge, the probability that the endpoints receive non-matching labels by $O(\sqrt{\varepsilon_{uv} \log k})$, where $1 - \varepsilon_{uv}$ is the edge's SDP contribution, using tail estimates for maxima of correlated Gaussians; concavity of the square root and averaging over edges finish the proof.

Key unstated prerequisites needed before this node is ready for formalization:

- The SDP relaxation for unique games with orthogonality and $\ell_2^{2}$ triangle constraints, and its approximate solvability in polynomial time.
- Gaussian estimates: tail bounds for standard normal variables and for the maximum of $k$ correlated Gaussians.
- The source's per-edge lemma for its rounding procedure.
- Jensen's inequality for the concave function $t \mapsto \sqrt{t}$ to average the per-edge bound.

## Depends on

- [Unique games](../../../../TheoryOfComputation/pcp-and-inapproximability/pcp-constructions/is-unique-game.md)
- [Optimum of a unique game](../../../../TheoryOfComputation/pcp-and-inapproximability/pcp-constructions/ug-opt.md)

## Proof depends on

- [Unique games](../../../../TheoryOfComputation/pcp-and-inapproximability/pcp-constructions/is-unique-game.md)
- [Optimum of a unique game](../../../../TheoryOfComputation/pcp-and-inapproximability/pcp-constructions/ug-opt.md)

## Sources

- M. Charikar, K. Makarychev and Y. Makarychev, "Near-optimal algorithms for unique games", Proceedings of the Thirty-Eighth Annual ACM Symposium on Theory of Computing (STOC 2006), 205–214, [https://doi.org/10.1145/1132516.1132547](https://doi.org/10.1145/1132516.1132547) (main theorem giving the $1 - O(\sqrt{\varepsilon \log k})$ guarantee, stated in Section 1, with the corresponding rounding algorithm and its analysis in the body of the paper).
