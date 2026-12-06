# Dynamic optimality

Fix $n \ge 1$, a finite request list $X = x_1, \ldots, x_m$ with keys in $\{1,\dots,n\}$, and a [strict binary search tree $T_0$ on that full key set](tree.md). A BST algorithm $A$ specifies a [strategy](strategy.md) for each initial tree, and is *online* if each of these strategies satisfies [online prefix dependence](online.md). Write $R_A(T_0,X)$ for the normalized cost of its chosen plan, as given by the [serving relation](the-binary-search-tree-access-model.md). Let $\mathrm{OPT}(X)$ be the cost of the fastest offline BST for $X$, starting from the best possible tree on the $n$ keys: $\mathrm{OPT}(X)=\min_{T_0}\mathrm{OPT}_{T_0}(X)$, where $\mathrm{OPT}_{T_0}(X)$ is the [offline minimum](is-offline-minimum.md) from the initial tree $T_0$.

An online BST algorithm $A$ is *dynamically optimal* if it executes all sufficiently long sequences $X$, here those with $m \ge n$, in time $O(\mathrm{OPT}(X))$: there is a constant $c>0$, independent of $n$, such that $R_A(T_0,X)\le c\,\mathrm{OPT}(X)$ for every $n\ge 1$, every initial tree $T_0$, and every $X$ with $m \ge n$.

Two questions are attached to this notion, and they are distinct.

- **Splay-tree conjecture** (Sleator and Tarjan, 1985): splay trees are dynamically optimal.
- **Existence of a dynamically optimal BST algorithm**: some online BST algorithm is dynamically optimal. Demaine, Harmon, Iacono and Pătraşcu (2007), who record that "It is not known whether such a data structure exists", attribute this form to Sleator and Tarjan. The splay-tree conjecture implies this existence claim; the converse need not hold.

Tango trees (Demaine, Harmon, Iacono and Pătraşcu, 2007) are $O(\log \log n)$-competitive online BST algorithms. Iacono's 2013 survey records that neither question had been resolved. Guo, Pettie, Skora and Wan (2026 preprint) prove that the Greedy binary search tree is $2^{O(\sqrt{\log \log n})}$-competitive, the first bound $f(n) = o(\log n)$ on its competitive ratio, and record that Greedy is widely conjectured to be $O(1)$-competitive. Their competitive ratio may grow with $n$, while dynamic optimality as defined here requires a constant factor. This page states the notion and both questions and asserts neither.

## Remarks

**The source's version.** Demaine, Harmon, Iacono and Pătraşcu write: "Let $\mathrm{OPT}(X)$ denote the number of unit-cost operations made by this fastest BST data structure for $X$. In other words, $\mathrm{OPT}(X)$ is the fastest any offline BST can execute $X$, because the model does not restrict how a BST access algorithm chooses its next move; thus in particular it may depend on future accesses. Here we suppose that the offline BST can start from the best possible BST storing the $n$ keys, in order to further minimize cost. This supposition does not reduce $\mathrm{OPT}(X)$ by more than an additive $O(n)$, because any BST can be rotated into any other at such a cost; thus starting with a particular BST would increase the cost by at most a constant factor assuming $m \ge cn$ for a sufficiently large constant $c$." They define: "An online BST data structure is dynamically optimal if it executes all sequences $X$ in time $O(\mathrm{OPT}(X))$. It is not known whether such a data structure exists. More generally, an online BST data structure is $c$-competitive if it executes all sufficiently long sequences $X$ in time at most $c\,\mathrm{OPT}(X)$." and speak of "a dynamically optimal (i.e., $O(1)$-competitive) online BST data structure" (Section 1.1, "Optimality"). Of their online BST data structures they write: "In particular, the algorithm's behavior depends only on the past" (Section 1.1), and Iacono defines: "A BST-model algorithm is *online* if its choice of BST unit cost primitives to execute search $x_{i}$ is a function of $x_{1},\ldots x_{i}$." (Section 1). The statement above takes "online" as online prefix dependence; reads "all sequences" as "all sufficiently long sequences", as their "dynamically optimal (i.e., $O(1)$-competitive)" does, and "sufficiently long" as $m \ge n$; and, since they do not fix the online structure's initial tree, requires the bound from every initial tree $T_0$, as Sleator and Tarjan's conjecture does ("any sequence of successful accesses on an $n$-node search tree"); see the Expansion. They also remark: "(Offline and with exponential time, one can of course design a dynamically optimal structure by simulating all possible offline BST structures that run in time at most $2m \lg n$ to determine the best one, before executing a single BST operation.)" (Section 1.3). Their abstract calls their result "the first major progress on Sleator and Tarjan's dynamic optimality conjecture of 1985 that $O(1)$-competitive binary search trees exist" (Abstract).

Iacono gives another formulation: "We consider search sequences $X$ of length $m$: $X=x_{1},x_{2},\ldots x_{m}$. To avoid issues with small sequences and the initial state of the tree, we assume $m$ is sufficiently long (often only $m=\Omega(n)$ is needed) and that the tree is in some canonical initial state." With "$\mathrm{OPT}(X)=\min_{A}R_{A}(X)$", he writes: "We refer to any BST algorithm $A$ such that $R_{A}(X)=O(\mathrm{OPT}(X)+f(n))$ for some $f(n)$ as *dynamically optimal*." (Section 1).

Sleator and Tarjan state their conjecture as: "CONJECTURE 1 (DYNAMIC OPTIMALITY CONJECTURE). Consider any sequence of successful accesses on an $n$-node search tree. Let $A$ be any algorithm that carries out each access by traversing the path from the root to the node containing the accessed item, at a cost of one plus the depth of the node containing the item, and that between accesses performs an arbitrary number of rotations anywhere in the tree, at a cost of one per rotation. Then the total time to perform all the accesses by splaying is no more than $O(n)$ plus a constant times the time required by algorithm $A$." (Section 7, p. 684).

## Depends on

- [Strict search trees on a fixed key set](tree.md)
- [The binary search tree access model](the-binary-search-tree-access-model.md)
- [Offline minimum BST cost](is-offline-minimum.md)
- [BST access strategies](strategy.md)
- [Online prefix dependence](online.md)

## Proof depends on

- [Attainment of the offline minimum](exists-offline-minimum.md)
- [Legal pointer steps](step.md)

## Expansion

Derived here, not stated in the source: for sequences of length $m \ge n$, the choice of initial tree matters only up to the constant. Any two trees on the key set can be joined by a sequence of pointer moves and rotations of cost $O(n)$, starting and ending at the respective roots, so $\mathrm{OPT}(X) \le \mathrm{OPT}_{T_0}(X) \le \mathrm{OPT}(X) + O(n)$ for every initial tree $T_0$: the offline strategy can join $T_0$ to a best initial tree at the beginning of its first access and then carry out the best-start plan. An online algorithm can likewise rotate any initial tree into a tree of its choice at the beginning of its first access, at cost $O(n)$ and whatever $X$ is. Since $\mathrm{OPT}(X) \ge m \ge n$ under the unit charge per request, these $O(n)$ terms are at most a constant times $\mathrm{OPT}(X)$. So the definition is unchanged, up to the constant $c$, if $\mathrm{OPT}(X)$ is taken from a fixed initial tree; and an online algorithm that meets the bound from one initial tree yields, by first rotating into that tree, an online algorithm that meets it from every initial tree.

Derived here, not stated in the source: for $m \ge n$ the definition is equivalent to the form of Sleator and Tarjan's conjecture, an additive $O(n)$ from every initial tree. There are $c$ and $C$ with $R_A(T_0,X) \le c\,\mathrm{OPT}_{T_0}(X) + Cn$ for every $n$, every $T_0$ and every $X$ with $m \ge n$ if and only if there is $c'$ with $R_A(T_0,X) \le c'\,\mathrm{OPT}(X)$ for all of them, by the estimates above. Iacono's formulation is weaker: from his canonical initial tree $T$, the definition gives $R_A(T,X) \le c\,\mathrm{OPT}(X) \le c\,\mathrm{OPT}_T(X)$, his bound with $f = 0$; the converse need not hold, as his $f$ may grow faster than $n$.

Derived here, not stated in the source: the same bound makes sense for any BST algorithm, online or not, but offline algorithms meet it trivially. The algorithm that follows, for each initial tree $T_0$ and each $X$, a plan of cost $\mathrm{OPT}_{T_0}(X)$ has $R_A(T_0,X) = \mathrm{OPT}_{T_0}(X) \le \mathrm{OPT}(X) + O(n) \le c\,\mathrm{OPT}(X)$ for $m \ge n$. This is why the definition asks for an online algorithm.

## Sources

- E. D. Demaine, D. Harmon, J. Iacono and M. Pătraşcu, "Dynamic optimality — almost", *SIAM Journal on Computing* 37(1):240–251, 2007, Section 1.1 ("Model" and "Optimality") and Section 1.3, quoted from the authors' copy of this version, <https://doi.org/10.1137/S0097539705447347>.
- J. Iacono, "In pursuit of the dynamic optimality conjecture", in *Space-Efficient Data Structures, Streams, and Algorithms*, LNCS 8066, Springer (2013), 236–250, <https://doi.org/10.1007/978-3-642-40273-9_16>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1306.0207v1.
- J. Iacono, "In pursuit of the dynamic optimality conjecture", preprint arXiv:1306.0207v1 (2013), Section 1 (his formulation of dynamic optimality and Conjecture 1), <https://arxiv.org/abs/1306.0207v1>.
- D. D. Sleator and R. E. Tarjan, "Self-adjusting binary search trees", *Journal of the ACM* 32(3):652–686, 1985, Section 7, Conjecture 1, p. 684, <https://doi.org/10.1145/3828.3835>.
- Y. Guo, S. Pettie, D. Skora and C. Wan, "The Greedy binary search tree is non-trivially competitive", preprint, 2026, arXiv:2608.04410, abstract
