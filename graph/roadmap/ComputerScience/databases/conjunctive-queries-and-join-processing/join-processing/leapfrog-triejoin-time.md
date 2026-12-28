# Running time of Leapfrog Triejoin

Fix a full natural join $Q$ with at least one attribute and an order of its attributes. The nonempty attribute sets $e$ cover all attributes. For nonempty finite set relations $R_e$, let $M=\max_e |R_e|$ and let the fractional cover bound be

$$
Q^*=\min_{x}\prod_e |R_e|^{x_e},\qquad
x_e\ge0,\quad \sum_{e\ni v}x_e\ge1\ \text{for each attribute }v.
$$

With ordered trie iterators on existing indexes, Leapfrog Triejoin enumerates the full join in $O_Q(Q^*\log(2+M))$ time. At each level it seeks lagging iterators forward to a common key, descending on matches and backtracking on exhaustion. The logarithm uses $2+M$ to cover singleton inputs. An empty relation allows the search to stop at initialization. Building the tries is outside this bound, and $Q^*$ is a worst-case bound, not the size of the particular output.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Cost conventions for full join algorithms](full-join-cost-conventions.md)

## Proof depends on

- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)
- [Query decomposition lemma for the AGM bound](../tractable-conjunctive-queries/join-processing-proof-ingredients/query-decomposition-lemma-for-the-agm-bound.md)

## Expansion

A good expansion first compares the statement with Theorem 4.2 and Corollary 4.3 of the paper cited below, including the families of instances for which they are stated. It then states on separate pages:

- the intersection of $k$ sorted lists by leapfrogging iterators, with a number of moves bounded by $k$ times the length of the shortest list plus $k$, failed searches included;
- the traversal of the tries, level by level;
- the bound of the sum of the shortest lengths over the visited prefixes, shared with [Generic-Join](indexed-generic-join-time.md).

## Sources

- The main result is derived here.
- T. L. Veldhuizen, *Leapfrog Triejoin: A Simple, Worst-Case Optimal Join Algorithm*, ICDT 2014, [arXiv:1210.0481v5](https://arxiv.org/html/1210.0481v5), abstract, §1, and §4, Theorem 4.2 and Corollary 4.3 (not read; unverified).
