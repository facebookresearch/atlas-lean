# Leapfrog Triejoin runs within the fractional cover bound up to a log factor

Veldhuizen's Leapfrog Triejoin computes a full conjunctive query whose input relations are presented by sorted trie iterators in time $O(Q^*(1+\log M))$, where $Q^*$ is the fractional edge cover bound for the given bounds on the relation sizes and $M$ is the largest of those size bounds; the constant depends only on the query.

Let $Q(v_0,\dots,v_{k-1})=R_1(\bar a_1),\dots,R_m(\bar a_m)$ be a full conjunctive query (no projections) with a fixed variable ordering $[v_0,\dots,v_{k-1}]$, satisfying the source's restrictions: each variable occurs at most once in each argument list, each argument list is a subsequence of the variable ordering, each relation symbol occurs at most once, and no constants occur. Its hypergraph has the variables as vertices and the argument sets of the atoms as edges ([Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)).

The cost model is that of the source. Each relation of $N$ tuples is given in sorted order and presented by a trie iterator: its tuples are the root-to-leaf paths of a trie with one level per argument. At each level the iterator offers the operations *key* and *atEnd* in time $O(1)$; *next* and *seek* to the least key at least a given key in time $O(\log N)$, with amortized time $O(1+\log(N/m'))$ when $m'$ keys are visited in ascending order; and the trie-navigation operations *open* and *up* in time $O(\log N)$. Balanced trees such as B-trees meet these requirements. Running times are data complexity: the query is fixed, and constant factors depending only on it are absorbed in the $O$.

Leapfrog Triejoin performs one leapfrog join per variable: for the current bindings of $v_0,\dots,v_{i-1}$, the values of $v_i$ are the intersection of the sets of $v_i$-values of the atoms containing $v_i$, computed by repeatedly seeking the iterator at the smallest key to the largest key; it backtracks through the variables in order.

**Theorem.** For bounds $N_1,\dots,N_m\ge1$ on the relation sizes, let $Q^*=\min_x\prod_{j=1}^mN_j^{x_j}$, the minimum over the fractional edge covers $x$ of the query's hypergraph, and $M=\max_jN_j$. On the instances with $|R_j|\le N_j$ for every $j$, Leapfrog Triejoin computes $Q$ in time $O(Q^*(1+\log M))$.

This is Corollary 4.3 of the source, obtained from Theorem 4.2 for families bounded by relation sizes, which are closed under renumbering.

## Proof outline

A leapfrog join of $k'$ unary relations, the smallest of size $N_{\min}$ and the largest of size $N_{\max}$, takes time $O(N_{\min}(1+\log(N_{\max}/N_{\min})))$. Summed over the backtracking search, the running time is $O((C_0+\dots+C_{k-1})(1+\log M))$, where $C_i$, the sum-min at depth $i$, adds over the tuples of the join of the atoms restricted to $v_0,\dots,v_{i-1}$ the minimum of the sizes of the sets intersected for $v_i$. Renumbering every relation at $v_i$, by renumbering the children of each trie node one level above $v_i$ as $0,1,2,\dots$, replacing the values of later variables by $0$ and removing duplicate tuples, gives another instance in the same size-bounded family whose output has exactly $C_i$ tuples. Thus $C_i$ is at most the largest output size of that family, which the [AGM output-size bound](agm-output-size-bound-for-join-queries.md) bounds by $Q^*$. Ngo, Ré and Rudra describe Leapfrog Triejoin as an instance of [Generic-Join](generic-join-runs-within-the-agm-bound.md) that, when $k\ge2$, takes $I=\{v_0,\dots,v_{k-2}\}$ (or equivalently $I=\{v_0\}$) for the attribute order $[v_0,\dots,v_{k-1}]$.

## Expansion

A good expansion adds pages for:

- the linear-iterator and trie-iterator interfaces with their cost requirements, and the leapfrog join with its running time (Veldhuizen, Sections 3.1–3.3, Proposition 3.1);
- the triejoin cost bound by the sum-mins $C_0,\dots,C_{k-1}$ (his Section 4.3 and Proposition 4.1);
- the renumbering transform and families of instances closed under it (his Sections 4.2, 4.4 and 4.5, and Proposition 5.1);
- the general bound $O(q(n)\log M(n))$ for families closed under renumbering (his Theorem 4.2).

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)

## Proof depends on

- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)

## Sources

- T. L. Veldhuizen, *Leapfrog Triejoin: A Simple, Worst-Case Optimal Join Algorithm*, Proc. 17th International Conference on Database Theory (ICDT 2014), OpenProceedings, pp. 96–106: Section 1 (running time $O(Q^*\log n)$, pp. 96–97), Section 3.1 (linear iterators and their costs, p. 98), Proposition 3.1 (p. 99), Sections 3.3–3.4 (trie iterators, the restrictions on queries and the algorithm, pp. 99–100), Sections 4.2–4.5 with Proposition 4.1 and Theorem 4.2 (pp. 101–102), the closure of size-bounded families under renumbering and Corollary 4.3 (p. 103), and Section 6.1 (p. 104). <https://openproceedings.org/2014/conf/icdt/Veldhuizen14.pdf>
- H. Q. Ngo, C. Ré and A. Rudra, *Skew strikes back: new developments in the theory of join algorithms*, SIGMOD Record 42(4) (2013) 5–16; numbers from arXiv:1310.3314v2, Section 4.2 (Leapfrog Triejoin as an instance of Algorithm 3). <https://arxiv.org/abs/1310.3314>
