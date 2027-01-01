# Running time of Leapfrog Triejoin

Fix a full natural join $Q$ with at least one attribute and an order of its attributes. The nonempty attribute sets $e$ cover all attributes. For nonempty finite set relations $R_e$, let $M=\max_e |R_e|$ and let the fractional cover bound be

$$
Q^*=\min_{x}\prod_e |R_e|^{x_e},\qquad
x_e\ge0,\quad \sum_{e\ni v}x_e\ge1\ \text{for each attribute }v.
$$

With ordered trie iterators on existing indexes, Leapfrog Triejoin enumerates the full join in $O_Q(Q^*\log(2+M))$ time. At each level it seeks lagging iterators forward to a common key, descending on matches and backtracking on exhaustion. The logarithm uses $2+M$ to cover singleton inputs. An empty relation allows the search to stop at initialization. Building the tries is outside this bound, and $Q^*$ is a worst-case bound, not the size of the particular output.

## Proof outline

If an input relation is empty, the join is empty. Otherwise every set that enters an intersection during the search is nonempty; the intersection itself may be empty. A leapfrog join of nonempty sorted lists, the smallest of size $N_{\min}$, makes $O_Q(N_{\min})$ moves of its iterators and so takes time $O_Q(N_{\min}\log(2+M))$: it seeks the iterator at the smallest key forward to the largest key and, when all keys are equal, emits the common key and advances one iterator. Let $v_0,\dots,v_{k-1}$ be the attributes in their order. Summed over the backtracking search, the running time is $O_Q((C_0+\dots+C_{k-1})\log(2+M))$, where $C_i$, the sum-min at depth $i$, adds over the tuples of the join of the relations restricted to $v_0,\dots,v_{i-1}$ the minimum of the sizes of the sets intersected for $v_i$. Renumbering every relation at $v_i$, by renumbering the children of each trie node one level above $v_i$ as $0,1,2,\dots$, replacing the values of later attributes by $0$ and removing duplicate tuples, gives another instance whose relations are no larger and whose join has exactly $C_i$ tuples. Thus $C_i\le Q^*$ by the [AGM output-size bound](agm-output-size-bound-for-join-queries.md).

## Remarks

The source's claims beyond the statement above (Veldhuizen, Sections 3.1–3.3). The query is fixed, and its size goes into the constants.

- **Costs of the iterators.** They are finer than the [costs assumed above](full-join-cost-conventions.md). For a relation with $N$ tuples, reading the current key and testing for exhaustion take time $O(1)$. An advance, a seek, the opening of a child level and the return to the parent level take time $O(\log(2+N))$ each. When $m$ distinct keys are visited in ascending order, advances and seeks take amortized time $O(1+\log(N/m))$ per key. Balanced trees such as B-trees provide such iterators.
- **One leapfrog join** (Proposition 3.1). For a fixed number of nonempty sorted lists, the shortest of size $N_{\min}$ and the longest of size $N_{\max}$, it takes time $O\bigl(N_{\min}(1+\log(N_{\max}/N_{\min}))\bigr)$.

The source writes these bounds as $O(\log N)$ and $O(N_{\min}\log(N_{\max}/N_{\min}))$. The added terms cover relations with one tuple and lists of equal size.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Cost conventions for full join algorithms](full-join-cost-conventions.md)

## Proof depends on

- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)
- [Query decomposition lemma for the AGM bound](../tractable-conjunctive-queries/join-processing-proof-ingredients/query-decomposition-lemma-for-the-agm-bound.md)

## Expansion

The statement is a precise form of Corollary 4.3 of the paper cited below, which follows from its Theorem 4.2 because families of instances bounded by relation sizes are closed under renumbering; the paper writes the factor as $\log M(n)$ for families of instance sets indexed by $n$. A good expansion states on separate pages:

- the linear and trie iterators with the costs they must meet (Sections 3.1 and 3.3 of the paper);
- the intersection of $k$ sorted lists by leapfrogging iterators, with a number of moves bounded by $k$ times the length of the shortest list plus $k$, failed searches included, and its running time (Proposition 3.1 of the paper);
- the traversal of the tries, level by level;
- the bound of the running time by the sum-mins $C_0,\dots,C_{k-1}$ (Section 4.3 of the paper and Proposition 4.1);
- the bound of the sum of the shortest lengths over the visited prefixes, shared with [Generic-Join](indexed-generic-join-time.md);
- the renumbering transform and families of instances closed under it (Sections 4.2, 4.4 and 4.5 of the paper, and Proposition 5.1);
- the general bound $O\bigl((1+q(n))(1+\log\max\{1,M(n)\})\bigr)$ for a family $(K_n)_{n\in\mathbb N}$ of instance sets closed under renumbering, where $q(n)$ and $M(n)$ are the largest output size and largest relation size over $K_n$ (Theorem 4.2 of the paper, which writes $O(q(n)\log M(n))$; the added terms cover families with only empty outputs or only one-tuple relations).

## Sources

- T. L. Veldhuizen, *Leapfrog Triejoin: A Simple, Worst-Case Optimal Join Algorithm*, Proc. 17th International Conference on Database Theory (ICDT 2014), OpenProceedings, pp. 96–106: Section 1 (pp. 96–97), Section 3.1 (linear iterators and their costs, p. 98), Proposition 3.1 (p. 99), Sections 3.3–3.4 (trie iterators, the restrictions on queries and the algorithm, pp. 99–100), Sections 4.2–4.5 with Proposition 4.1 and Theorem 4.2 (pp. 101–102), and the closure of size-bounded families under renumbering and Corollary 4.3 (p. 103). <https://openproceedings.org/2014/conf/icdt/Veldhuizen14.pdf>
- T. L. Veldhuizen, *Leapfrog Triejoin: A Simple, Worst-Case Optimal Join Algorithm*, ICDT 2014, [arXiv:1210.0481v5](https://arxiv.org/html/1210.0481v5), abstract, §1, and §4, Theorem 4.2 and Corollary 4.3 (not read; unverified).
