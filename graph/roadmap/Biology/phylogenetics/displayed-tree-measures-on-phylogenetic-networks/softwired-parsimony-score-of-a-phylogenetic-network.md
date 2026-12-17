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

**The source's version.** Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "The evolutionary network model": an evolutionary, or phylogenetic, network *N* = (*V*, *E*) on a taxon set *χ* is a rooted directed acyclic graph whose leaf set *L*(*N*) is in bijection with *χ*, and *V* splits into $V_T$, the *tree nodes*, of in-degree below two, and $V_N$, the *network nodes*, of in-degree two or more.

Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "Evolutionary network characterization": a network *N* induces a tree *T* when *T* arises from *N* in two steps: (1) at every node whose in-degree exceeds one, all incoming network edges but one are deleted, and (2) every node with in-degree 1 and out-degree 1, with parent *u* and child *v*, is bypassed, its two edges being replaced by a single edge joining *u* to *v*; $\mathcal{T}(N)$ collects every tree that *N* induces.

Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "Evolutionary network characterization": for an evolutionary network *N* in which $V_N = \{v_1, \dots, v_\ell\}$ and $\mathrm{indegree}(v_i) = \rho_i$, the number *m* of induced trees satisfies $m \le \prod_{i=1}^{\ell} \rho_i$.

Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "Parsimony of evolutionary networks", Definition 2: given sequences S, a tree is a maximum parsimony tree for S when its leaves are labelled by S, its internal nodes carry labels, and its parsimony score is minimal.

Than, Ruths and Nakhleh, BMC Bioinformatics 9 (2008), Results and discussion, "Parsimony of evolutionary networks", Definition 3: TCost(T, $s_i$) is site $s_i$'s parsimony score on the tree T.

## Sources

- C. Than, D. Ruths and L. Nakhleh, "PhyloNet: a software package for analyzing and reconstructing reticulate evolutionary relationships", BMC Bioinformatics 9 (2008), 322, <https://doi.org/10.1186/1471-2105-9-322>, PMCID PMC2533029. Results and discussion: "The evolutionary network model", "Evolutionary network characterization" and "Parsimony of evolutionary networks", Definitions 1–3.
