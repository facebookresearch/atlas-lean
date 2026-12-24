# Dynamic optimality

Fix $n \ge 1$, a finite request list $X = x_1, \ldots, x_m$ with keys in $\{1,\dots,n\}$, and a [strict binary search tree $T_0$ on that full key set](tree.md). A BST algorithm $A$ specifies a [strategy](strategy.md) for each initial tree, and is *online* if each of these strategies satisfies [online prefix dependence](online.md). Write $R_A(T_0,X)$ for the normalized cost of its chosen plan, as given by the [serving relation](the-binary-search-tree-access-model.md). Write $\mathrm{OPT}_{T_0}(X)$ for the [offline minimum](is-offline-minimum.md) from the initial tree $T_0$, and $\mathrm{OPT}(X)=\min_{T_0}\mathrm{OPT}_{T_0}(X)$ for the least cost of an offline plan for $X$ that may also choose its initial tree on the $n$ keys.

An online BST algorithm $A$ is *dynamically optimal* if there is a constant $c>0$, independent of $n$, such that $R_A(T_0,X)\le c\,\mathrm{OPT}(X)$ for every $n\ge 1$, every initial tree $T_0$, and every $X$ with $m \ge n$. The page uses the $O(1)$-competitive form of the definition, which Demaine, Harmon, Iacono and Pătraşcu identify with dynamic optimality (Section 1.1), and makes two choices of its own: a sufficiently long request list is one with $m \ge n$, and the bound holds from every initial tree $T_0$.

Two questions are attached to this notion, and they are distinct.

- **Splay-tree conjecture** (Sleator and Tarjan, 1985, Section 7, Conjecture 1, p. 684): splay trees are dynamically optimal.
- **Existence of a dynamically optimal BST algorithm**: some online BST algorithm is dynamically optimal. The splay-tree conjecture implies this existence claim; the converse need not hold. Demaine, Harmon, Iacono and Pătraşcu (2007) note that no such algorithm is known and credit the conjecture that one exists to Sleator and Tarjan (Section 1.1 and the abstract).

Tango trees (Demaine, Harmon, Iacono and Pătraşcu, 2007, abstract) are $O(\log \log n)$-competitive online BST algorithms. Iacono's 2013 survey records that neither question had been resolved (arXiv:1306.0207v1, abstract). Guo, Pettie, Skora and Wan (2026 preprint) prove that the Greedy binary search tree is $2^{O(\sqrt{\log \log n})}$-competitive, the first bound $f(n) = o(\log n)$ on its competitive ratio, and record that Greedy is widely conjectured to be $O(1)$-competitive. Their competitive ratio may grow with $n$, while dynamic optimality as defined here requires a constant factor. This page states the notion and both questions and asserts neither.

## Remarks

The source's claims beyond the statement above. Demaine, Harmon, Iacono and Pătraşcu measure a request list $X$ by $\mathrm{OPT}(X)$, the least cost at which any BST algorithm can serve it. Since their model lets an algorithm choose each move however it likes, that best algorithm may plan with the whole of $X$ in view, and they also let it begin from the cheapest tree on the $n$ keys. That freedom changes $\mathrm{OPT}(X)$ by $O(n)$ at most, since rotations can turn any tree on the keys into a given one at that cost; so once $m$ is a large enough constant multiple of $n$, starting from a fixed tree costs only a bounded factor more (Section 1.1). They define an online BST data structure as one whose next operation depends on what it has already seen, call it dynamically optimal when its running time on every request list $X$ is $O(\mathrm{OPT}(X))$, and $c$-competitive when its running time on every sufficiently long $X$ is at most $c\,\mathrm{OPT}(X)$; stating their goal, they treat dynamic optimality as $O(1)$-competitiveness (Section 1.1). They also remark that, given exponential time, an offline structure can be made dynamically optimal: before its first operation it tries every offline BST algorithm whose running time is at most $2m \lg n$ and then follows the cheapest (Section 1.3).

Iacono considers request lists $X = x_1, \ldots, x_m$ long enough, often $m = \Omega(n)$, to avoid effects of short lists and of the initial tree, served from a fixed canonical initial tree. Taking $\mathrm{OPT}(X)$ as the least cost $R_A(X)$ over all BST algorithms $A$, he calls $A$ dynamically optimal if $R_A(X) = O(\mathrm{OPT}(X) + f(n))$ for some function $f$, and he calls an algorithm online if the unit-cost operations it uses to serve $x_i$ depend only on $x_1, \ldots, x_i$ (Section 1).

Sleator and Tarjan conjecture that, on every list of successful requests in a search tree with $n$ nodes, splaying costs at most $O(n)$ more than a constant multiple of the cost of any algorithm that reaches each requested node by walking down from the root, paying one more than the node's depth, and that may restructure the tree between requests by rotations at any nodes, paying one for each (Section 7, Conjecture 1, p. 684).

## Depends on

- [Strict search trees on a fixed key set](tree.md)
- [The binary search tree access model](the-binary-search-tree-access-model.md)
- [Offline minimum BST cost](is-offline-minimum.md)
- [BST access strategies](strategy.md)
- [Online prefix dependence](online.md)

## Proof depends on

- [Attainment of the offline minimum](exists-offline-minimum.md)
- [Legal pointer steps](step.md)

## Sources

- E. D. Demaine, D. Harmon, J. Iacono and M. Pătraşcu, "Dynamic optimality — almost", *SIAM Journal on Computing* 37(1):240–251, 2007; <https://doi.org/10.1137/S0097539705447347>, abstract, Section 1.1 ("Model" and "Optimality") and Section 1.3
- J. Iacono, "In pursuit of the dynamic optimality conjecture", in *Space-Efficient Data Structures, Streams, and Algorithms*, LNCS 8066, Springer, 2013, 236–250; <https://doi.org/10.1007/978-3-642-40273-9_16>; locators for this work follow the numbering of the preprint below (not read; unverified)
- J. Iacono, "In pursuit of the dynamic optimality conjecture", preprint arXiv:1306.0207v1, 2013; <https://arxiv.org/abs/1306.0207v1>, Section 1
- D. D. Sleator and R. E. Tarjan, "Self-adjusting binary search trees", *Journal of the ACM* 32(3):652–686, 1985; <https://doi.org/10.1145/3828.3835>, Section 7, Conjecture 1, p. 684
- Y. Guo, S. Pettie, D. Skora and C. Wan, "The Greedy binary search tree is non-trivially competitive", preprint, 2026, arXiv:2608.04410, abstract
