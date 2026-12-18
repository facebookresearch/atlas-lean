# Randomized O(log k)-competitive online metric bipartite matching

Is there a randomized online algorithm for minimum-cost metric bipartite matching with $k$ servers that is $O(\log k)$-competitive on every metric space? The best ratio in the cited sources is $O(\log^2 k)$, while no randomized algorithm beats a ratio of order $\log k$.

**Problem.** A metric space $(M,d)$ and $k \ge 1$ server points $s_1, \dots, s_k \in M$, not necessarily distinct, are known in advance. Request points $r_1, \dots, r_k \in M$ arrive one at a time; on arrival, $r_t$ must be matched irrevocably to a server not matched before. The cost is $\sum_{t=1}^{k} d(r_t, s_{\pi(t)})$ for the resulting bijection $\pi$, and $\mathrm{OPT}$ is the minimum cost of a perfect matching between requests and servers chosen with all requests known.

**Question.** Is there a constant $C$ such that for every $k \ge 2$, every metric space and every choice of servers there is a randomized online algorithm with $\mathbb{E}[\mathrm{ALG}] \le C\log k \cdot \mathrm{OPT}$ for every request sequence fixed in advance of its random choices (an oblivious adversary)?

## Depends on

None.

## Proof depends on

None.

## What would settle it

- A positive answer: an algorithm with a proved $O(\log k)$ ratio on every metric, for instance an $O(\log k)$ algorithm on hierarchically separated trees combined with an embedding argument that loses only a constant factor.
- A negative answer: metrics and server sets forcing every randomized algorithm to ratio $\omega(\log k)$, which would separate this problem from the uniform metric where $\Theta(\log k)$ holds.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Kalyanasundaram and Pruhs and, independently, Khuller, Mitchell and Vazirani introduced the problem and showed that the optimal deterministic ratio is $2k-1$. Meyerson, Nanavati and Poplawski gave a randomized $O(\log^3 k)$-competitive algorithm, and Bansal, Buchbinder, Gupta and Naor improved it to $O(\log^2 k)$, noting that no randomized algorithm has ratio below $\ln k$ and stating that the main open question is an $O(\log k)$ algorithm or a better lower bound. On the uniform metric, and on hierarchically separated trees of suitable form, $O(\log k)$ ratios are achieved in that work.

## Sources

- B. Kalyanasundaram and K. Pruhs, "Online weighted matching", Journal of Algorithms 14(3) (1993) 478–488.
- S. Khuller, S. G. Mitchell and V. V. Vazirani, "On-line algorithms for weighted bipartite matching and stable marriages", Theoretical Computer Science 127(2) (1994) 255–267.
- A. Meyerson, A. Nanavati and L. Poplawski, "Randomized online algorithms for minimum metric bipartite matching", Proceedings of the 17th ACM-SIAM Symposium on Discrete Algorithms (2006).
- N. Bansal, N. Buchbinder, A. Gupta and J. Naor, "A randomized $O(\log^2 k)$-competitive algorithm for metric bipartite matching", Algorithmica 68 (2014), [doi:10.1007/s00453-012-9676-9](https://doi.org/10.1007/s00453-012-9676-9); conference version in Proceedings of ESA 2007, [author copy](https://www.tau.ac.il/~nivb/download/matching-esa07.pdf).
