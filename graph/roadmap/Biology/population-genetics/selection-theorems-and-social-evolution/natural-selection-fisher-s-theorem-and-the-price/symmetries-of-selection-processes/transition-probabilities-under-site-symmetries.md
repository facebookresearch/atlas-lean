# Symmetries of a selection process preserve transition probabilities

Let $(G,p)$ be a [selection process](../selection-process.md) on a finite set $G$ of genetic sites. A state $\mathbf x\in\{0,1\}^G$ assigns an allele to each site. In state $\mathbf x$, the parentage map $\alpha:G\to G$ and mutation set $U\subseteq G$ have joint probability $p_{\mathbf x}(\alpha,U)$. The fixation axiom requires a site $g$ and maps $\alpha_1,\ldots,\alpha_m$ with $\sum_U p_{\mathbf x}(\alpha_k,U)>0$ for every $k$ and every state $\mathbf x$, such that $\alpha_1\circ\cdots\circ\alpha_m$ sends every site to $g$. The empty composite is the identity and is allowed when $G$ is a singleton.

The [next state](../next.md) has allele $x_{\alpha(g)}$ at each $g\notin U$ and $1-x_{\alpha(g)}$ at each $g\in U$. Write $P_{\mathbf x\to\mathbf y}$ for the [transition probability](../transition.md), the sum of $p_{\mathbf x}(\alpha,U)$ over the pairs producing $\mathbf y$ from $\mathbf x$. For a map $\tau:G\to G$, put $(\mathbf x_\tau)_g=x_{\tau(g)}$.

Let $\sigma$ belong to the [symmetry group](../symmetry-group.md) of $(G,p)$. That is, $\sigma$ is a [permutation](../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) of $G$ satisfying the [symmetry condition](../is-symmetry.md) for every $\mathbf x,\alpha,U$:

$$p_{\mathbf x}(\alpha,U)=p_{\mathbf x_\sigma}(\sigma^{-1}\circ\alpha\circ\sigma,\sigma^{-1}(U)).$$

Then for all states $\mathbf x,\mathbf y$,

$$P_{\mathbf x\to\mathbf y}=P_{\mathbf x_\sigma\to\mathbf y_\sigma}.$$

## Sources

- Benjamin Allen, "Symmetry in models of natural selection", *Journal of The Royal Society Interface* 20 (2023), 20230306, <https://doi.org/10.1098/rsif.2023.0306>. Numbering as in the preprint arXiv:2307.06495v1, <https://arxiv.org/abs/2307.06495v1>: Sections 2–4, the definition of symmetry, Theorem 1 and Lemma 1.
