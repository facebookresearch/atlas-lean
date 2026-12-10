# Marking algorithm is 2H_k-competitive for paging

This page describes the randomized marking algorithm for paging. It asks how the expected number of page faults of this algorithm compares with that of the optimal offline algorithm, on every request sequence.

Consider paging with a fast memory of $k$ pages, equivalently the uniform $k$-server problem on $n > k$ vertices, against an oblivious adversary. A request to a page not in fast memory is a page fault and costs $1$. The cost of an algorithm on a request sequence is its number of page faults. Let $H_k = 1 + \frac12 + \dots + \frac1k$.

A randomized online algorithm is $c$-competitive if there is a constant $a$ such that, for every request sequence $\sigma$ and every algorithm $B$ (including the optimal offline algorithm, which knows $\sigma$ in advance), its expected cost on $\sigma$ is at most $c$ times the cost of $B$ on $\sigma$, plus $a$.

The *marking algorithm* works as follows. Each requested page is marked; when $k + 1$ pages are marked, all marks except the one on the page just requested are erased. On a request to a page not in fast memory, a page chosen uniformly at random among the unmarked pages in fast memory is evicted.

**Theorem.** The marking algorithm is $2H_k$-competitive: on every request sequence its expected cost is at most $2H_k$ times the optimal offline cost, up to an additive constant.

## Sources

- A. Fiat, R. M. Karp, M. Luby, L. A. McGeoch, D. D. Sleator and N. E. Young, "Competitive paging algorithms", *Journal of Algorithms* 12(4):685–699, 1991; arXiv:cs/0205038, <https://arxiv.org/abs/cs/0205038>: Section 3, Theorem 1.
