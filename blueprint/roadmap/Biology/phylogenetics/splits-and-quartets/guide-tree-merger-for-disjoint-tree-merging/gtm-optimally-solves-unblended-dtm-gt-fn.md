# GTM optimally solves unblended DTM-GT-FN

This page concerns the Guide Tree Merger (GTM) algorithm. GTM joins leaf-disjoint constraint trees into one tree by adding connecting edges chosen with the help of a guide tree. The question is how well GTM solves the unblended guide-tree merging problem, and how fast.

**Definitions.** Trees are unrooted and leaf-labelled by a taxon set $S$, and $L(t)$ denotes the leaf set of a tree $t$. For $S'\subseteq S$, $T|S'$ is the homeomorphic subtree induced on $S'$ (degree-two nodes suppressed). Each edge $e$ of a tree $t$ defines a bipartition $\pi_e$ of $L(t)$. Each tree $t$ is identified with its set $C(t)=\{\pi_e : e\in E(t)\}$ of edge bipartitions, and the false-negative distance is $FN(A,B)=|C(B)\setminus C(A)|$. A **compatibility supertree** for $\mathcal T=\{T_1,\dots,T_k\}$ is a tree $T$ with $L(T)=\bigcup_iL(T_i)$ and $T|L(T_i)=T_i$ for all $i$.

**Unblended DTM-GT-FN.** The input is a set of leaf-disjoint binary trees $\mathcal T=\{T_1,\dots,T_k\}$ (constraint trees) and a guide tree $T^*$ on $S=\bigcup_iL(T_i)$. The output is a compatibility supertree $T$ minimising $|C(T^*)\setminus C(T)|$, where $T$ must be obtained by connecting the trees of $\mathcal T$ with new edges (so each $T_i$ remains a connected piece of $T$).

**Terminology.** The leaf sets $L(T_i)$ are the constraint sets. A bipartition $\pi=A|B$ violates a constraint tree $T_i$ when $T_i$ has no edge defining $\pi|L(T_i)=A\cap L(T_i)\,|\,B\cap L(T_i)$. The constraint sets that have leaves on both sides of an edge of $T^*$ determine its type:

- with none, the edge is a bridge edge;
- with exactly one, the edge lies within that constraint set;
- with two or more, the edge violates convexity.

**Guide Tree Merger (GTM).**

1. collapse every edge of $T^*$ whose bipartition, restricted to some $L(T_i)$, is not a bipartition of $T_i$ ("violates a constraint tree");
2. collapse every edge of $T^*$ with two or more constraint sets on both sides ("violates convexity");
3. recursively rejoin: at a border node (an end of a bridge edge, i.e. one with no constraint set on both sides, or a node where edges lying in two different constraint sets meet, refined to separate them) delete an edge $e$, rejoin the two sides, and reconnect them by subdividing, in each side, an edge whose bipartition restricted to that side's constraint sets matches an edge of $T^*$ incident with $e$.

**Theorem.** The Guide Tree Merger algorithm solves Unblended DTM-GT-FN optimally in $O(N^2)$ time, $N=|S|$ being the total number of species.

## Expansion

After steps 1 and 2 every surviving edge of $T^*$ is either a bridge between constraint sets or lies within exactly one constraint set and induces a bipartition already present in that constraint tree. The rejoin step adds exactly the bridges needed to separate the constraint sets and refines the collapsed tree so that it induces every constraint tree. The output therefore keeps every guide-tree bipartition compatible with an unblended merge, which minimises the missing branches; hashing bipartitions gives the quadratic time. Blending can be necessary for the global optimum: for the caterpillar $(1,(2,(3,(4,(5,(6,(7,8)))))))$ and constraint trees $(1,(5,(6,7)))$, $(2,(3,(4,8)))$, the true tree interleaves the two subsets and cannot be formed by adding a single connecting edge.

## Sources

- Smirnov V, Warnow T, "Unblended disjoint tree merging using GTM improves species tree estimation" (2020), the GTM algorithm (section "The GTM method") with Theorem 2, <https://doi.org/10.1186/s12864-020-6605-1>, PMCID PMC7161100.
