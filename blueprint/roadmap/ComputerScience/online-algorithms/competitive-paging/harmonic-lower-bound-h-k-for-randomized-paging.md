# Harmonic lower bound H_k for randomized paging

This page asks how small the competitive factor of a randomized online paging algorithm can be. The algorithm faces an oblivious adversary, which fixes the requests without seeing the algorithm's random choices.

Consider paging with a fast memory of $k$ pages, equivalently the uniform $k$-server problem on $n > k$ vertices, against an oblivious adversary. A request to a page not in fast memory is a page fault and costs $1$. The cost of an algorithm on a request sequence is its number of page faults. Let $H_k = 1 + \frac12 + \dots + \frac1k$.

A randomized online algorithm is $c$-competitive if there is a constant $a$ such that, for every request sequence $\sigma$ and every algorithm $B$ (including the optimal offline algorithm, which knows $\sigma$ in advance), its expected cost on $\sigma$ is at most $c$ times the cost of $B$ on $\sigma$, plus $a$.

**Theorem.** No randomized online paging algorithm is $c$-competitive with $c < H_k$, for any $1 \le k \le n - 1$.

The lower bound is proved by an adversary that restricts requests to $k + 1$ pages and tracks, for each page, the probability that the algorithm does not hold it. In each phase it forces expected cost at least $H_k$, while the optimal offline cost is $1$. Raghavan gives a different proof from a generalization of Yao's minimax principle.

## Sources

- A. Fiat, R. M. Karp, M. Luby, L. A. McGeoch, D. D. Sleator and N. E. Young, "Competitive paging algorithms", *Journal of Algorithms* 12(4):685–699, 1991; arXiv:cs/0205038, <https://arxiv.org/abs/cs/0205038>: Section 5, Theorem 4 and Corollary 5.
