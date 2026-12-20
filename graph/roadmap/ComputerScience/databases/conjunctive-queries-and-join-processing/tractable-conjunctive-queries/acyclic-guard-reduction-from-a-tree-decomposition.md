# Acyclic guard reduction from a tree decomposition

Fix an integer $k \ge 1$. Let $q = \mathrm{Answer} \mathrel{:-} R_1(\bar u_1), \dots, R_n(\bar u_n)$ (with $n \ge 1$) be a Boolean conjunctive query, let $D$ be a database with active domain $\mathrm{Dom}(D)$, and let $(T, \chi)$ with $T = (V_T, E_T)$ be a [tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md) of the [Gaifman graph $G_q$](treewidth-of-a-conjunctive-query.md) of [width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-width-at-most.md).

For each node $s \in V_T$, let $R_s$ be a fresh relation symbol of arity $|\chi(s)|$ (not in the schema of $D$ and distinct for distinct $s$), and let $\bar x_s$ be a tuple listing each variable of $\chi(s)$ once in a fixed order. Define the expanded Boolean conjunctive query

$$\widehat{q} \;:\quad \mathrm{Answer} \mathrel{:-} R_1(\bar u_1), \dots, R_n(\bar u_n), \bigwedge_{s \in V_T} R_s(\bar x_s)$$

and the expanded database $\widehat{D}$ that agrees with $D$ on every relation symbol of the original schema and assigns $R_s^{\widehat{D}} = \mathrm{Dom}(D)^{|\chi(s)|}$ for every $s \in V_T$ (with $\mathrm{Dom}(D)^0 = \{()\}$ when $\chi(s) = \emptyset$). Then:

1. $q(D) = \widehat{q}(\widehat{D})$;
2. for every $i \in \{1, \dots, n\}$, the set $X_i$ of variables occurring in $\bar u_i$ satisfies $X_i \subseteq \chi(s_i)$ for some $s_i \in V_T$;
3. $\widehat{q}$ is acyclic, meaning that its hypergraph $H_{\widehat{q}}$ (with vertices the variables of $\widehat{q}$ and hyperedges the variable sets of its atoms) admits a [join tree](../join-processing/has-join-tree.md);
4. under the size conventions $\lVert \emptyset \rVert = \lVert () \rVert = 1$ and $\lVert u \rVert = 1$ for every variable or constant $u$, with hidden constants depending on $k$, the expanded query and database satisfy $\lVert \widehat{q} \rVert = O(\lVert q \rVert + \lVert T \rVert)$ and $\lVert \widehat{D} \rVert = O(\lVert D \rVert + \lVert D \rVert^{k+1} \cdot \lVert T \rVert)$.

## Depends on

- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Treewidth of a conjunctive query](treewidth-of-a-conjunctive-query.md)
- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-width-at-most.md)
- [Join tree](../join-processing/has-join-tree.md)

## Proof depends on

- [Every clique lies in a bag](../../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-bag-superset.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Chapter 2 (cost model and size conventions, pp. 18-19), Definitions 18.1 and 18.2 (p. 152), and the Boolean-case construction in the proof of Theorem 21.11 (p. 181).
- H. L. Bodlaender, "A linear time algorithm for finding tree-decompositions of small treewidth", Technical Report RUU-CS-92-27, Utrecht University, September 1992, <https://dspace.library.uu.nl/handle/1874/16670>, Lemma 2.2(i) (p. 4) (every clique of a graph is contained in some bag of any tree-decomposition).
