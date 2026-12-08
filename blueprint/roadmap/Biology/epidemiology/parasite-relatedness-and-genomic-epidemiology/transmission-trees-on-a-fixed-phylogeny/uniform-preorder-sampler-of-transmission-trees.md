# Uniform preorder sampler of transmission trees

This page concerns drawing a transmission tree at random from those compatible with a fixed rooted binary phylogeny, viewed as admissible partitions of its nodes. It gives a procedure that places the nodes one by one in preorder with precomputed partition counts, and asks what law its output follows and what each draw costs.

Let $T$ be a rooted binary phylogeny without branch lengths, with root $r$ and tips $t_1, \dots, t_n$, each tip the one sample of its host. An admissible partition of the node set of $T$ is a partition in which each part contains exactly one tip and the nodes of each part induce a connected subgraph of $T$. $\mathcal{P}(T)$ is the set of admissible partitions, and the part of $t_i$ is the part that contains $t_i$. For a node $u$, $T_u$ is the subtree of $T$ that consists of $u$, all its descendants and the edges between them (a single tip when $u$ is a tip), regarded as a tree in its own right; a tip $t_j$ descends from $u$ when $t_j$ is a tip of $T_u$. $T_u^*$ is the tree obtained from $T_u$ by attaching a single extra tip to its root by one edge, and $\mathcal{P}(T_u^*)$ is its set of admissible partitions. $\mathcal{P}_i(T) \subseteq \mathcal{P}(T)$ is the set of partitions in which $r$ lies in the same part as $t_i$, and for a tip $t_j$ of $T_u$, $\mathcal{P}_j(T_u)$ is defined in the same way with $T_u$ in place of $T$. Preprocessing is the postorder traversal that records $|\mathcal{P}(T_u)|$, $|\mathcal{P}(T_u^*)|$ and $|\mathcal{P}_j(T_u)|$ for every node $u$ and every tip $t_j$ of $T_u$. A preorder traversal reaches each node after its parent.

**Theorem.** Assign $r$ to the part of $t_i$ with probability $|\mathcal{P}_i(T)|/|\mathcal{P}(T)|$. Then traverse in preorder: when a node $u$ is reached whose parent is in the part of $t_i$, put $u$ in the same part if $t_i$ descends from $u$ (forced by connectedness); otherwise put $u$ in its parent's part with probability $(|\mathcal{P}(T_u^*)| - |\mathcal{P}(T_u)|)/|\mathcal{P}(T_u^*)|$, and in the part of tip $t_j$ of $T_u$ with probability $|\mathcal{P}_j(T_u)|/|\mathcal{P}(T_u^*)|$. The output is a uniformly distributed element of $\mathcal{P}(T)$, and each sample costs $O(n)$ after preprocessing.

## Depends on

- [Counting transmission trees compatible with a phylogeny](counting-transmission-trees-compatible-with-a-phylogeny.md)
- [Recurrence for partitions with a known root part](recurrence-for-partitions-with-a-known-root-part.md)

## Proof depends on

- [Counting transmission trees compatible with a phylogeny](counting-transmission-trees-compatible-with-a-phylogeny.md)
- [Recurrence for partitions with a known root part](recurrence-for-partitions-with-a-known-root-part.md)

## Expansion

The sampler is a sequential decomposition of the uniform law: at each node, the conditional probability of each choice equals the number of admissible completions consistent with it divided by the number consistent with the choices so far, and these counts are exactly the precomputed quantities. The same recursions extend to incomplete sampling (unsampled hosts), several samples per host, and bounds on infectious periods, giving a fast reference distribution for comparing model-based reconstructions of who infected whom.

## Sources

- M. D. Hall, C. Colijn, "Transmission trees on a known pathogen phylogeny: enumeration and sampling", Molecular Biology and Evolution 36(6) (2019) 1333–1343, section "Sampling Uniformly from P(T)", <https://doi.org/10.1093/molbev/msz058>, PMCID PMC6526902.
