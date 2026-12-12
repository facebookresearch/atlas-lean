# Softwired parsimony score of a phylogenetic network

Let $\Sigma$ be a finite state alphabet and $W : \Sigma \times \Sigma \to \mathbb{R}_{\ge 0}$ a substitution cost with $W(\sigma, \sigma) = 0$ (the identity cost $W(\sigma_1, \sigma_2) = [\sigma_1 \ne \sigma_2]$ gives the Hamming distance). For equal-length sequences $x, y \in \Sigma^k$ put $H(x, y) = \sum_{i=1}^{k} W(x_i, y_i)$.

**Trees.** For a rooted tree $T$ whose vertices $v$ carry sequences $s_v$, the parsimony score is $\sum_{(u,v) \in E(T)} H(s_u, s_v)$. For a tree $T$ with leaves labelled by taxa and one alignment column (site) $s$, $\mathrm{TCost}(T, s)$ is the minimum of this score over all assignments of states to the vertices of $T$ that carry no taxon; it is the small-parsimony cost computed by Sankoff's algorithm. The page assumes that $\mathrm{TCost}$ minimizes also over the states of leaves that carry no taxon.

**Networks.** Let $N$ be an evolutionary (phylogenetic) network over a taxon set $X$: a rooted, directed, acyclic graph with a bijection between $X$ and its leaves. A tree $T$ is induced by $N$ if it is obtained from $N$ by (1) removing, at each vertex of in-degree larger than one, all but one of the arcs into it, and (2) replacing each vertex of in-degree and out-degree $1$, with parent $u$ and child $v$, by an arc from $u$ to $v$. Let $\mathcal{T}(N)$ be the set of trees induced by $N$; if the vertices of in-degree at least $2$ have in-degrees $\rho_1, \dots, \rho_\ell$, then $N$ induces at most $\prod_{i=1}^{\ell} \rho_i$ trees. For an alignment $\mathcal{A} = (s_1, \dots, s_k)$ of $k$ sites, each site $s_i : X \to \Sigma$ assigning a state to every taxon, the **parsimony score of $N$** is

$$\mathrm{NCost}(N, \mathcal{A}) = \sum_{i=1}^{k} \min_{T \in \mathcal{T}(N)} \mathrm{TCost}(T, s_i).$$

Replacing single sites by non-overlapping blocks of sites, each block forced to evolve on a single induced tree, gives the block version of the score.

## Depends on

- [Sankoff's algorithm](../likelihood-and-parsimony/small-parsimony-problem/sankoff.md)

## Proof depends on

- [Sankoff's cost is attained](../likelihood-and-parsimony/small-parsimony-problem/exists-edge-cost-eq-sankoff.md)

## Remarks

**The source's version.** Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "The evolutionary network model": "An evolutionary (phylogenetic) network *N* = (*V*, *E*) over the set *χ* of taxa is a rooted, directed, acyclic graph such that there is a bijection between *χ* and the set *L*(*N*) of the network's leaves" and "The set *V* is partitioned into two sets: $V_T$, the set of *tree nodes*, which are the nodes with in-degree smaller than two, and $V_N$, the set of *network nodes*, which are the nodes with in-degree greater than or equal to two."

Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "Evolutionary network characterization": "A tree *T* is induced by a network *N* if *T* is obtained from *N* as follows: (1) for each node of in-degree larger than one, remove all but one of the network edges incident into it, and (2) for every node of in-degree and out-degree 1, and whose parent is *u* and child is *v*, remove the two edges incident with it, and add an edge from *u* to *v*. We denote by … the set of all trees induced by *N*" (symbol elided: $\mathcal{T}(N)$).

Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "Evolutionary network characterization": "An evolutionary network *N* with …, such that …, induces *m* trees, where …" (formulas elided; stated below): $V_N = \{v_1, \dots, v_\ell\}$, $\mathrm{indegree}(v_i) = \rho_i$ and $m \le \prod_{i=1}^{\ell} \rho_i$.

Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "Parsimony of evolutionary networks", Definition 2: "Given a set S of sequences, a maximum parsimony tree for S is a tree leaf-labeled by S and assigned labels for the internal nodes, of minimum parsimony score" (italics not reproduced).

Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "Parsimony of evolutionary networks", Definition 3: "where TCost(T, $s_i$) is the parsimony score of site $s_i$ on tree T" (italics not reproduced).

## Sources

- C. Than, D. Ruths and L. Nakhleh, "PhyloNet: a software package for analyzing and reconstructing reticulate evolutionary relationships", BMC Bioinformatics 9 (2008), 322, <https://doi.org/10.1186/1471-2105-9-322>, PMCID PMC2533029. Results and discussion: "The evolutionary network model", "Evolutionary network characterization" and "Parsimony of evolutionary networks", Definitions 1–3.
