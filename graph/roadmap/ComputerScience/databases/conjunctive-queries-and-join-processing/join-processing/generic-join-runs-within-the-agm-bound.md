# Generic-Join runs within the AGM bound

With its input relations indexed in advance, Ngo–Ré–Rudra's Generic-Join computes a full natural join of $m$ relations on $n$ attributes in time $\tilde O\bigl(mn\prod_F|R_F|^{x_F}\bigr)$ for every fractional edge cover $x$, that is, within $mn$ times the [AGM output-size bound](agm-output-size-bound-for-join-queries.md) up to a logarithmic factor.

Let $Q=\Join_{F\in E}R_F$ be a full natural join query with hypergraph $H=(V,E)$, whose edges are nonempty and cover $V$, with $n=|V|\ge1$ attributes and $m=|E|\ge1$ relations, each $R_F$ a finite relation over the attribute set $F$ ([Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)). Generic-Join is the recursive algorithm of [Generic-Join computes the full join](generic-join-computes-the-full-join.md): for $|V|=1$ it returns $\bigcap_F R_F$; otherwise it picks any $I$ with $1\le|I|<|V|$, computes $L$, the Generic-Join of the projections of the relations meeting $I$ onto $I$, and for each $t_I\in L$ computes $Q[t_I]$, the Generic-Join of the projections onto $J=V\setminus I$ of the tuples of the relations meeting $J$ that agree with $t_I$, and returns $\bigcup_{t_I\in L}\{t_I\}\times Q[t_I]$.

The cost model is that of the source. The relations are indexed in advance, so that the inputs of every recursive call are available when it is made; the linear-time preprocessing that builds the indexes is not counted. With these indexes an intersection $\bigcap_F R_F$ of $m$ sets is computed in time $\tilde O(m\min_F|R_F|)$, where $\tilde O$ hides a factor logarithmic in the input size. Every relation is assumed nonempty.

**Theorem.** Let $Q$ be as above with every $R_F$ nonempty, and let $x=(x_F)_{F\in E}$ be a fractional edge cover of $H$: $x_F\ge0$ and $\sum_{F\ni v}x_F\ge1$ for every $v\in V$. Then Generic-Join, with any choice of $I$ at each call, computes $Q$ in time

$$
\tilde O\Bigl(mn\prod_{F\in E}|R_F|^{x_F}\Bigr).
$$

## Proof outline

Induction on $|V|$; write $E_I$ and $E_J$ for the relations meeting $I$ and $J$. For $|V|=1$ every edge contains the single attribute, so $\sum_F x_F\ge1$ and $\min_F|R_F|\le\prod_F|R_F|^{x_F}$ (all sizes are at least $1$), and the intersection takes time $\tilde O(m\min_F|R_F|)$. For $|V|\ge2$, the restriction of $x$ to the relations meeting $I$ is a fractional edge cover of the projected query, and projections are no larger than the relations, so computing $L$ takes time $\tilde O(m|I|\prod_{F\in E_I}|R_F|^{x_F})$. Every relation in a recursive query $Q[t_I]$ is nonempty: if $F$ meets $I$, membership $t_I\in L$ gives a tuple of $R_F$ that agrees with $t_I$, while relations on edges disjoint from $I$ are unchanged. Computing $Q[t_I]$ therefore takes time $\tilde O(m(n-|I|)\prod_{F\in E_J}|R_F\ltimes t_I|^{x_F})$. Summing over $t_I\in L$ with the [query decomposition lemma](../tractable-conjunctive-queries/join-processing-proof-ingredients/query-decomposition-lemma-for-the-agm-bound.md) bounds the total by $\tilde O\bigl(m|I|\prod_F|R_F|^{x_F}+m(n-|I|)\prod_F|R_F|^{x_F}\bigr)=\tilde O\bigl(mn\prod_F|R_F|^{x_F}\bigr)$.

## Remarks

The source's claims beyond the statement above (Section 4.2). It obtains two known algorithms from Generic-Join. NPRR ([Running time of the NPRR join algorithm](nprr-join-time.md)) takes an edge $J\in E$ and $I=V\setminus J$, and answers each sub-query $Q[t_I]$ by the cheaper of two methods. Leapfrog Triejoin numbers the attributes $1,\dots,n$ and takes $I=\{1,\dots,n-1\}$, or equally $I=\{1\}$. The source cites for it T. L. Veldhuizen, "Leapfrog Triejoin: a worst-case optimal join algorithm", arXiv e-prints, October 2012 (arXiv:1210.0481); see [Running time of Leapfrog Triejoin](leapfrog-triejoin-time.md).

With a total order on the attributes, $I$ can consist of the first attribute at every call. The page on the [running time of Generic-Join in a fixed attribute order](indexed-generic-join-time.md) states the bound for that choice, with the cost of building the indexes and with constants that may depend on the query.

## Expansion

The page on [cost conventions for full join algorithms](full-join-cost-conventions.md) states the access model for a search along one attribute order. A good expansion adds a page for the access model that Section 4.2 of the source uses with any choice of $I$. It should specify the indexed operations that make each projected restriction $\pi_{J\cap F}(R_F\ltimes t_I)$ available to a recursive call, including membership, intersection and iteration over the smallest indexed set, together with the costs of iterating over $L$ and emitting the output union. The resulting page should be listed under `## Depends on`.

## Depends on

- [Full natural join](full-join.md)
- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Generic-Join computes the full join](generic-join-computes-the-full-join.md)

## Proof depends on

- [Query decomposition lemma for the AGM bound](../tractable-conjunctive-queries/join-processing-proof-ingredients/query-decomposition-lemma-for-the-agm-bound.md)

## Sources

- H. Q. Ngo, C. Ré and A. Rudra, *Skew strikes back: new developments in the theory of join algorithms*, SIGMOD Record 42(4) (2013) 5–16; numbers from arXiv:1310.3314v2: Section 4.1, Lemma 4.1 (query decomposition lemma), and Section 4.2, Algorithm 3 (Generic-Join), the indexing assumption and the running-time analysis after it, and the descriptions of NPRR and Leapfrog Triejoin as instances of Algorithm 3. <https://arxiv.org/abs/1310.3314>
- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, *Worst-case optimal join algorithms*, PODS 2012, pp. 37–48, published version hosted by an author, Section 2 (p. 40: the assumption that every relation is nonempty). <https://cse.buffalo.edu/faculty/atri/papers/algos/paper49.Ngo.pdf>
