# Running time of the NPRR join algorithm

Let $Q$ be a full natural join of $m\ge 1$ finite nonempty set relations $R_e$ on nonempty attribute sets covering $n\ge 1$ attributes. Given a fractional edge cover $x$, so $x_e\ge 0$ and $\sum_{e\ni v}x_e\ge 1$ at every attribute $v$, the join algorithm of Ngo, Porat, Ré and Rudra computes all tuples of $Q$ in time

$$
O\left(mn\prod_e |R_e|^{x_e}+n^2\sum_e |R_e|+m^2n\right).
$$

Here the query size is explicit. The terms account respectively for join evaluation, input preprocessing and query planning. The bound assumes linear input-plus-output join operations, amortized with hashing; sorting instead permits an additional logarithmic factor. An empty relation allows an immediate empty result once detected.

## Proof outline

The algorithm (Algorithm 2 of the published paper cited below) builds a binary query-plan tree from an arbitrary order of the relations, derives a total order of the attributes from the tree, builds hash indexes on the relations, and computes the join recursively along the tree (Procedure 4 there). At an internal node with anchor relation $R_a$ it solves a left subproblem. It then extends each tuple of the left subproblem in one of two ways. The first scans the matching tuples of $R_a$ and filters them by the other relations. The second solves the right subproblem, the join of the other relations, restricted by the tuple, on the remaining attributes of $R_a$, and keeps a returned tuple only if it matches a tuple of $R_a$; the test is needed, since the other relations can have a common extension that $R_a$ does not contain. If $x_a\ge1$, it scans. If $x_a<1$, it takes the way with the smaller bound: it compares the number of matching tuples of $R_a$ with the AGM bound of the right subproblem for the weights $x_e/(1-x_a)$ of the other relations, which cover the attributes of $R_a$. The running time follows from Lemma 3.5 there, of which the statement is the special case at the root of the tree, and from Hölder's inequality. For NPRR as an instance of Generic-Join, see the Remarks of [Generic-Join runs within the AGM bound](generic-join-runs-within-the-agm-bound.md).

## Remarks

The source's claims beyond the statement above, with page numbers of the published version.

- **The three terms** (Remark 3.3, p. 42). The middle term disappears when the relations carry the indexes (HT1)–(HT3) below in advance. The bound is best for a cover $x$ that minimizes $\sum_ex_e\log|R_e|$. Preparing the indexes for one known query costs $O(n^2\sum_e|R_e|)$; preparing them once for all later queries costs $O(n\cdot n!\sum_e|R_e|)$.
- **Preprocessing in the RAM model** (footnote 3, p. 40). It can be linear in the worst case, with a possibly very large use of space, by Lemma A.3 of J. Flum, M. Frick and M. Grohe, "Query evaluation via tree-decompositions", *J. ACM* 49(6) (2002), 716–752. Perfect hashing with constant worst-case lookup time, such as cuckoo hashing, avoids the excess space and builds the indexes in expected linear time. Search trees give a worst-case bound with one more logarithmic factor.
- **Restriction** (Section 3.2.1, p. 43). For a relation $R$ on the attributes $S$, a set $A\subset S$ and a tuple $t_A$, the section $R[t_A]$ is the set of tuples $t_{S\setminus A}$ with $(t_A,t_{S\setminus A})\in R$.
- **The indexes** (Section 3.2.3, p. 43). For a relation $R_e$, disjoint sets $\bar K,\bar A\subseteq e$ and a key $t\in D^{\bar K}$, (HT1) decides whether $t\in\pi_{\bar K}(R_e)$ and (HT2) returns the number $|\pi_{\bar A}(R_e[t])|$, both in time $O(1+|\bar K|)$, and (HT3) lists the tuples of $\pi_{\bar A}(R_e[t])$ in time linear in their number when there are any.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Cost conventions for full join algorithms](full-join-cost-conventions.md)

## Proof depends on

- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)

## Expansion

A good expansion adds pages for:

- the query-plan tree of a join query and the total order of its attributes (Section 3.2.2 and Algorithm 3 of the published version);
- the three families of hash indexes (HT1)–(HT3) and the time to build them (Section 3.2.3 there);
- the recursive procedure Recursive-Join (Section 3.2.4 there, Procedure 4) with its output and, separately, its running-time bound (Lemma 3.5 there), whose proof uses Hölder's inequality.

## Sources

- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, *Worst-case optimal join algorithms*, PODS 2012, pp. 37–48, published version hosted by an author: Section 2 (p. 40: nonempty relations, Definition 2.1 and footnote 3 on the RAM model and preprocessing), Section 3.2, Theorem 3.2 and Remark 3.3 (p. 42), and Sections 3.2.1–3.2.4 with Lemma 3.5. <https://cse.buffalo.edu/faculty/atri/papers/algos/paper49.Ngo.pdf>
- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, *Worst-case Optimal Join Algorithms*, PODS 2012, [arXiv:1203.1952](https://arxiv.org/pdf/1203.1952), Theorem 5.1 and Remark 5.2, and §2, footnote 3, for the assumption on join operations (not read; unverified).
