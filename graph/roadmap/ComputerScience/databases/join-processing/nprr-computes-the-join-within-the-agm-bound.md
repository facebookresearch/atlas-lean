# NPRR computes the join within the AGM bound

The algorithm of Ngo, Porat, Ré and Rudra computes a full natural join of $m$ relations on $n$ attributes in time $O\bigl(mn\prod_e N_e^{x_e}+n^2\sum_e N_e+m^2n\bigr)$ for every fractional edge cover $x$, where $N_e$ are the relation sizes; the first term is $mn$ times the [AGM output-size bound](agm-output-size-bound-for-join-queries.md).

Let $H=(V,E)$ be the hypergraph of a natural join query $\Join_{e\in E}R_e$ ([Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)), with $n=|V|$ attributes and $m=|E|$ relations, and let $N_e=|R_e|$ be the number of tuples of $R_e$. Every relation is assumed nonempty, $N_e\ge1$. The model is the RAM model.

**Theorem.** Let $x=(x_e)_{e\in E}$ be any point of the fractional cover polytope, $\sum_{e\ni v}x_e\ge1$ for every $v\in V$ and $x_e\ge0$ for every $e\in E$. Then the join $\Join_{e\in E}R_e$ can be computed in time

$$
O\Bigl(mn\prod_{e\in E}N_e^{x_e}+n^2\sum_{e\in E}N_e+m^2n\Bigr).
$$

## Proof outline

The algorithm (Algorithm 2 of the source) builds a binary query-plan tree from an arbitrary order of the relations, derives a total order of the attributes from the tree, builds hash indexes on the relations, and computes the join recursively along the tree (Procedure 4). At an internal node it solves a left subproblem and then, for each of its tuples, either loops over the matching tuples of the node's anchor relation and filters them, or solves the corresponding right subproblem, choosing by the AGM bound of that subproblem for a rescaled fractional cover. The running time follows from the source's Lemma 3.5, of which the theorem is the special case at the root of the tree, and from Hölder's inequality. Ngo, Ré and Rudra describe the same algorithm as an instance of [Generic-Join](generic-join-runs-within-the-agm-bound.md) that picks $J\in E$ and $I=V\setminus J$ and uses the bound $\min\{p,q\}\le p^zq^{1-z}$ for $p,q\ge0$, $z\in[0,1]$ to choose between the two strategies.

## Remarks

The source's claims beyond the statement above. Remark 3.3 states: "In the running time above, $m^2n$ is the query preprocessing time, $n^2\sum_{e\in E}N_e$ is the data preprocessing time, and $mn\prod_{e\in E}N_e^{x_e}$ is the query evaluation time. If all relations in the database are indexed in advance to satisfy three conditions (HT1), (HT2), and (HT3) from Section 3.2.3, then we can remove the term $n^2\sum_{e\in E}N_e$ from the running time. To make the bound tight, the fractional cover solution $x$ should be the best fractional cover in terms of the linear objective $\sum_e(\log N_e)\cdot x_e$. The data-preprocessing time of $O(n^2\sum_eN_e)$ is for a single known query. If we were to index all relations in advance without knowing which queries to be evaluated, then the advance-indexing takes $O(n\cdot n!\sum_eN_e)$-time. This price is paid once, up-front, for an arbitrary number of future queries." (p. 42). Footnote 3 states: "As shall be seen later, the worst-case preprocessing time is linear in the RAM model using the ‘lazy array’ technique of Lemma A.3 of Flum, Frick, and Grohe [11], at the expense of potentially huge space overhead. To remove this excess space, we can build a set of hash indices in expected linear time using any perfect hashing scheme with worst-case constant time, e.g., Cuckoo hashing. Also, one can build a search tree for each relation to ensure a worst-case guarantee but with an extra log factor in the running time." (p. 40). Section 3.2.1 defines restriction notation: "Consider any relation $R$ with attribute set $S$. Let $A\subset S$ and $t_A$ be a fixed tuple. Then, $\pi_A(R)$ denotes the projection of $R$ on to attributes in $A$ and, $R[t_A]:=\pi_{S\setminus A}(R\ltimes\{t_A\})=\{t_{S\setminus A}\mid(t_A,t_{S\setminus A})\in R\}$." (p. 43). Section 3.2.3 states: "Each hash table is described by a triple $(i,\bar K,\bar A)$ where $i\in[m]$, $\bar K\subseteq e_i$ is the search key, and $\bar A\subseteq e_i\setminus\bar K$ are the value attributes. For each such triple, our algorithm builds three hash tables that map hash keys $t\in D^{\bar K}$ to one of three data types below." It then gives: "(HT1) A hash table that maps $t$ to a Boolean that is true if $t\in\pi_{\bar K}(R_{e_i})$. Thus, we can decide for any fixed tuple $t\in D^{\bar K}$ whether $t\in\pi_{\bar K}(R_{e_i})$ in time $O(|\bar K|)$." "(HT2) A hash table that maps each $t$ to $|\pi_{\bar A}(R_{e_i}[t])|$, i.e., the number of tuples $u\in\pi_{\bar K\cup\bar A}(R_{e_i})$ such that $t_{\bar K}=u_{\bar K}$. For a fixed $t\in D^{\bar K}$, this can be queried in time $O(|\bar K|)$." "(HT3) A hash table that returns all tuples $u\in\pi_{\bar A}(R_{e_i}[t])$ in time linear in the output size (if the output is not empty)." (Section 3.2.3, p. 43).

## Expansion

A good expansion adds pages for:

- the query-plan tree of a join query and the total order of its attributes (Ngo–Porat–Ré–Rudra, Section 3.2.2, Algorithm 3);
- the three families of hash indexes (HT1)–(HT3) and the time to build them (their Section 3.2.3);
- the recursive procedure Recursive-Join (their Section 3.2.4, Procedure 4) with its output and running-time bound (their Lemma 3.5), whose proof uses Hölder's inequality.

## Depends on

- [Full natural join](full-join.md)
- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)

## Proof depends on

None.

## Sources

- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, *Worst-case optimal join algorithms*, PODS 2012, pp. 37–48, published version hosted by an author: Section 2 (p. 40: nonempty relations, Definition 2.1 and footnote 3 on the RAM model and preprocessing), Section 3.2, Theorem 3.2 and Remark 3.3 (p. 42), and Sections 3.2.1–3.2.4 with Lemma 3.5. <https://cse.buffalo.edu/faculty/atri/papers/algos/paper49.Ngo.pdf>
- H. Q. Ngo, C. Ré and A. Rudra, *Skew strikes back: new developments in the theory of join algorithms*, SIGMOD Record 42(4) (2013) 5–16; numbers from arXiv:1310.3314v2, Section 4.2 (NPRR as an instance of Algorithm 3). <https://arxiv.org/abs/1310.3314>
