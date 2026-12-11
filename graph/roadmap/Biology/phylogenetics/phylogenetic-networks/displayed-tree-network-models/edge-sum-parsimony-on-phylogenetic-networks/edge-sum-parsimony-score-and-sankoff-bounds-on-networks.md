# Edge-sum parsimony score and Sankoff bounds on networks

**Setting.** Let $N$ be a rooted phylogenetic network (a rooted DAG with leaves $[n]$, tree vertices of in-degree one and reticulate vertices of in-degree two), $\Sigma$ a finite state set, and $\lambda : [n] \to \Sigma$ a character. An **extension** is a map $\hat\lambda : V(N) \to \Sigma$ agreeing with $\lambda$ on leaves. For a cost matrix $C = (c_{ij})$ and edge $e = (u,v)$, write $w_e(\hat\lambda) = c_{\hat\lambda(u)\hat\lambda(v)}$. Two parsimony criteria are

$$P_1(\hat\lambda) = \min_{T \in \mathcal T(N)} \sum_{e \in E(T)} w_e(\hat\lambda), \qquad P_2(\hat\lambda) = \sum_{e \in E(N)} w_e(\hat\lambda),$$

where $\mathcal T(N)$ is the set of trees displayed by $N$. The edge-sum (hardwired) score is $\min_{\hat\lambda} P_2(\hat\lambda)$. If $N$ has $r$ reticulations, the root has out-degree two, every tree vertex has out-degree two and every reticulate vertex out-degree one, every edge has an endpoint that is a tree vertex, and every tree vertex has a child that is not reticulate, then each of the $2^r$ ways of deleting one incoming edge per reticulation and suppressing degree-two vertices yields a tree on the full leaf set, so $N$ displays at most $2^r$ trees.

**Lower bound.** Fix a pre-order traversal of $N$ and, for each reticulate vertex $w$, designate the incoming edge from its parent traversed first in that pre-order (matching the source's traversal condition, which holds in its time-consistent networks). Run Sankoff's recursion in post-order over $N$, letting each reticulate vertex take two possibly different states, one for each incoming edge, and counting its subtree once along its designated edge (the lower bound below holds for any choice of designated incoming edge, while the upper-bound score update uses this pre-order designation): Then $S_v(i) = \sum_{w} \min_j \big(c_{ij} + S_w(j)\big) + \sum_{w'} \min_j c_{ij}$, where $w$ ranges over the children of $v$ that are not reticulate or are reached by their designated edge, and $w'$ over the reticulate children reached by their other incoming edge. Then

$$\min_i S_{\mathrm{root}}(i) \le \min_{\hat\lambda} P_2(\hat\lambda),$$

since the relaxation drops only the requirement that a reticulate vertex's two copies agree. If the relaxed optimum is conflict-free at every reticulate vertex, it is optimal.

**Upper bound.** Any conflict-free extension gives an upper bound; the source's Algorithm 2 obtains one by a pre-order pass that fixes the root state $i_r$ with $S_{\mathrm{root}}(i_r) = S = \min_i S_{\mathrm{root}}(i)$ and propagates Sankoff back-pointers. At a conflicting reticulate vertex $w$, with designated parent $v$ (traversed first in the pre-order) and non-designated parent $v'$ assigned states $i$ and $i'$ and back-pointer states $j = t(v,w)(i) \ne j' = t(v',w)(i')$, it keeps the state $j$ supplied by the designated parent $v$ (no minimization over the states of $w$), and starting from $S' = S$ it updates the score at each such vertex as $S' \leftarrow S' - c_{i'j'} + c_{i'j}$. Because the designated edges and tree edges form a spanning arborescence whose subtree costs match $S$, the final $S'$ is the exact edge-sum score of the resulting conflict-free extension. A Fitch-style variant gives an upper bound on the number of state changes under unit costs for any network and a lower bound for networks without sister reticulations.

## Depends on

- [Sankoff's algorithm](../../../likelihood-and-parsimony/small-parsimony-problem/sankoff.md)

## Expansion

On a tree, Sankoff's algorithm is exact because each vertex has a single parent and subtrees interact only through it. In a network a reticulate vertex is reachable from two parents, so treating its two incoming edges as independent copies turns the DAG into a tree-shaped relaxation whose optimum can only be lower. The edge-sum criterion charges substitutions on every reticulate edge, so adding reticulations is penalized rather than rewarded, in contrast with $P_1$, which can only decrease as edges are added and so tends to overestimate reticulation; that makes $P_2$ suited to comparing networks with different numbers of reticulations. On networks with at most ten leaves and two reticulations, the lower and upper bounds coincided with the exhaustive optimum in almost all cases tested.

## Sources

- L. Kannan, W. C. Wheeler, "Maximum Parsimony on Phylogenetic networks", Algorithms for Molecular Biology 7:9 (2012), parsimony criteria $P_1$, $P_2$, Algorithms 1–2 (extended Sankoff lower and upper bounds) and the Fitch extension, <https://doi.org/10.1186/1748-7188-7-9>, PMCID PMC3377548.
