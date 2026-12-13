# NPRR computes the join within the AGM bound

The algorithm of Ngo, Porat, Ré and Rudra computes a full natural join of $m$ relations on $n$ attributes in time $O\bigl(mn\prod_e N_e^{x_e}+n^2\sum_e N_e+m^2n\bigr)$ for every fractional edge cover $x$, where $N_e$ are the relation sizes; the first term is $mn$ times the [AGM output-size bound](agm-output-size-bound-for-join-queries.md).

Let $H=(V,E)$ be the hypergraph of a natural join query $\Join_{e\in E}R_e$ ([Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)), with $n=|V|$ attributes and $m=|E|$ relations, and let $N_e=|R_e|$ be the number of tuples of $R_e$. Every relation is assumed nonempty, $N_e\ge1$: an empty relation is detected in linear time and gives an empty output. The model is the RAM model. The source builds its indexes in worst-case linear time with the lazy-array technique of Flum, Frick and Grohe, at a potentially large cost in space; hash indexes built in expected linear time with a perfect hashing scheme of worst-case constant lookup time avoid that space, and search trees give a worst-case guarantee with an extra logarithmic factor.

**Theorem.** Let $x=(x_e)_{e\in E}$ be any point of the fractional cover polytope, $\sum_{e\ni v}x_e\ge1$ for every $v\in V$ and $x_e\ge0$ for every $e\in E$. Then the join $\Join_{e\in E}R_e$ can be computed in time

$$
O\Bigl(mn\prod_{e\in E}N_e^{x_e}+n^2\sum_{e\in E}N_e+m^2n\Bigr).
$$

Here $m^2n$ is the query preprocessing time, $n^2\sum_eN_e$ the data preprocessing time and $mn\prod_eN_e^{x_e}$ the query evaluation time. The source's index conditions are: (HT1) membership in a projection $\pi_K(R_e)$ is decided in time $O(|K|)$; (HT2) the number of matching projected tuples $|\pi_A(R_e[t])|$ is returned in time $O(|K|)$; and (HT3) those matching tuples are returned in time linear in the nonempty output size. If all relations are indexed in advance for the key and value sets induced by the query's attribute order, the term $n^2\sum_eN_e$ can be dropped. The data preprocessing time $O(n^2\sum_eN_e)$ is for one known query; indexing all relations in advance for arbitrary future queries takes time $O(n\cdot n!\sum_eN_e)$. The bound is smallest for a fractional cover that minimizes $\sum_e(\log N_e)x_e$.

## Proof outline

The algorithm (Algorithm 2 of the source) builds a binary query-plan tree from an arbitrary order of the relations, derives a total order of the attributes from the tree, builds hash indexes on the relations, and computes the join recursively along the tree (Procedure 4). At an internal node it solves a left subproblem and then, for each of its tuples, either loops over the matching tuples of the node's anchor relation and filters them, or solves the corresponding right subproblem, choosing by the AGM bound of that subproblem for a rescaled fractional cover. The running time follows from the source's Lemma 3.5, of which the theorem is the special case at the root of the tree, and from Hölder's inequality. Ngo, Ré and Rudra describe the same algorithm as an instance of [Generic-Join](generic-join-runs-within-the-agm-bound.md) that picks $J\in E$ and $I=V\setminus J$ and uses the bound $\min\{p,q\}\le p^zq^{1-z}$ for $p,q\ge0$, $z\in[0,1]$ to choose between the two strategies.

## Expansion

A good expansion adds pages for:

- the query-plan tree of a join query and the total order of its attributes (Ngo–Porat–Ré–Rudra, Section 3.2.2, Algorithm 3);
- the three families of hash indexes (HT1)–(HT3) and the time to build them (their Section 3.2.3);
- the recursive procedure Recursive-Join (their Section 3.2.4, Procedure 4) with its output and running-time bound (their Lemma 3.5), whose proof uses Hölder's inequality.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)

## Proof depends on

None.

## Sources

- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, *Worst-case optimal join algorithms*, PODS 2012, pp. 37–48, published version hosted by an author: Section 2 (p. 40: nonempty relations, Definition 2.1 and footnote 3 on the RAM model and preprocessing), Section 3.2, Theorem 3.2 and Remark 3.3 (p. 42), and Sections 3.2.1–3.2.4 with Lemma 3.5. <https://cse.buffalo.edu/faculty/atri/papers/algos/paper49.Ngo.pdf>
- H. Q. Ngo, C. Ré and A. Rudra, *Skew strikes back: new developments in the theory of join algorithms*, SIGMOD Record 42(4) (2013) 5–16; numbers from arXiv:1310.3314v2, Section 4.2 (NPRR as an instance of Algorithm 3). <https://arxiv.org/abs/1310.3314>
