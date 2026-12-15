# Convex reformulation of the branch-length MLE

This page covers estimating the branch lengths of a given rooted tree topology from characters that evolve under an irreversible mutation model. Ancestral states are filled in by conservative maximum parsimony. The page asks which optimization problem the maximum likelihood estimator solves.

**Model.** Let $\mathcal T$ be a rooted tree topology on $n$ sampled cells with node set $V$, edge set $E$ and branch lengths $l \in \mathbb R_{\ge 0}^{E}$, where $l_e$ is the length of edge $e$. $\mathcal T_l$ is the chronogram obtained by giving $\mathcal T$ the lengths $l$. It is ultrametric when all leaves are at the same distance from the root, and that distance is its depth. Each of $k$ independent characters starts in the unmutated state $0$ at the root and evolves along $\mathcal T_l$ by the irreversible continuous-time Markov chain with rate matrix

$$Q = \begin{pmatrix} -c & c q_1 & c q_2 & \cdots \\ 0 & 0 & 0 & \cdots \\ \vdots & & \ddots \end{pmatrix}, \qquad P(t) = \begin{pmatrix} e^{-ct} & (1 - e^{-ct}) q_1 & (1 - e^{-ct}) q_2 & \cdots \\ 0 & 1 & 0 & \cdots \\ \vdots & & \ddots \end{pmatrix},$$

where $c > 0$ is the mutation (cut) rate and $q$ a distribution over mutated states $1, 2, \dots$; mutated states never change again. Write $\theta = (l, c, q)$. Missing entries are assumed ignorable (missing always completely at random: the missingness mask $\tilde R \in \{0,1\}^{\tilde n \times k}$, with $\tilde R_{v,i} = 0$ for a missing entry, is independent of the complete data $\tilde Z$, the states at all $\tilde n$ nodes, and has a law $g_\phi$ whose parameters $\phi$ are distinct from $\theta = (l, c, q)$). The data at all nodes are $\tilde X_{v,i} = \tilde Z_{v,i}$ if $\tilde R_{v,i} = 1$ and $\tilde X_{v,i} = -1$ (missing) otherwise, and only the leaf rows are observed. $p_{\theta,\phi}$ denotes the joint law of $(\tilde Z, \tilde R)$. Ancestral states are filled in by a conservative maximum-parsimony reconstruction $\tilde x$ that leaves ambiguous states missing ($-1$) and agrees with the observed data at the leaves. The maximum likelihood estimator of the branch lengths computed with $\tilde x$ is a maximizer, over $l$ with $\mathcal T_l$ ultrametric, of $\max_{c, q, \phi} \log p_{\theta,\phi}(\tilde X = \tilde x)$. For node $v$ and character $i$, let $u = \mathrm{gpa}_i(v)$ be the nearest ancestor with an observed state, and let $l_{uv}$ be the path length from $u$ to $v$, which is the sum of the $l_e$ along that path. Let

$$\mathrm{uncuts}(u \to v) = \#\{i : \mathrm{gpa}_i(v) = u,\ \tilde x_{u,i} = \tilde x_{v,i} = 0\}, \qquad \mathrm{cuts}(u \to v) = \#\{i : \mathrm{gpa}_i(v) = u,\ \tilde x_{u,i} = 0,\ \tilde x_{v,i} > 0\}.$$

In the objective below, the sum runs over all pairs of nodes $u, v \in V$. The MAP estimator with $\lambda$ pseudocount cuts and uncuts per edge adds to this objective the log-likelihood of $\lambda$ uncut characters and $\lambda$ cut characters on each edge, $\sum_{e \in E} \lambda \big[ -l_e + \log(1 - e^{-l_e}) \big]$.

**Theorem (convex reformulation).** The maximum likelihood estimator of the branch lengths, computed with the reconstruction $\tilde x$ in place of the unobserved ancestral states, does not depend on $q$, and, after fixing the scale by requiring unit tree depth, is obtained by rescaling to unit depth a maximizer of

$$\max_{l \ge 0,\ \mathcal T_l \text{ ultrametric}} \ \sum_{u, v} \Big[ -\mathrm{uncuts}(u \to v)\, l_{uv} + \mathrm{cuts}(u \to v)\, \log\big(1 - e^{-l_{uv}}\big) \Big]$$

(taking $c = 1$). This is a convex optimization problem in the edge lengths, and it remains convex after adding a minimum branch length $l_e \ge \epsilon$ and $\lambda$ pseudocount cuts and uncuts per edge (a MAP estimator).

## Expansion

By independence of sites and the structure of the conservative reconstruction, the log-likelihood is a sum over observed ancestor-descendant transitions $u \to v$ of $\log P(t)$ entries: an unmutated-to-unmutated transition contributes $-c\, l_{uv}$, a fresh mutation contributes $\log(1 - e^{-c l_{uv}}) + \log q_{\tilde x_{v,i}}$, and a retained mutation contributes $0$. The $\log q$ terms are free of $l$ and drop out. Lengths and rate are confounded only through the product $c\,l$, so normalizing depth to $1$ is equivalent to solving at $c = 1$ and rescaling. Each $l_{uv}$ is a linear function of the edge lengths, $x \mapsto -a x$ is linear and $x \mapsto \log(1 - e^{-x})$ is concave on $(0, \infty)$, and ultrametricity is a set of linear equalities, so the problem is the maximization of a concave function over a polyhedron. A coupling argument shows that a proper subtree whose leaves and reconstructed nodes share one state can always be collapsed to zero length without lowering the likelihood (the homogeneous subtree collapse theorem), which is why the minimum-length and pseudocount regularizers are needed.

## Sources

- S. Prillo, A. Ravoor, N. Yosef, Y. S. Song, "ConvexML: Fast and Accurate Branch Length Estimation under Irreversible Mutation Models, Illustrated through Applications to CRISPR/Cas9-Based Lineage Tracing", Systematic Biology 75(1) (2026) 115, Materials and Methods, section Maximum Likelihood Estimation of Branch Lengths, Equations (11)-(16) and the text after Equations (15) and (16), <https://doi.org/10.1093/sysbio/syaf054>, PMCID PMC12805672.
