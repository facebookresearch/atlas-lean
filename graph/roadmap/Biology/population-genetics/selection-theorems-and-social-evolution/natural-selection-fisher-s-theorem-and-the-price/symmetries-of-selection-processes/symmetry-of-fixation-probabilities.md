# Symmetry of fixation probabilities without mutation

Let $(G,p)$ be a [selection process](../selection-process.md) on a finite set $G$ of genetic sites, with states $\mathbf x\in\{0,1\}^G$. Suppose there is no mutation: for every state $\mathbf x$ and parentage map $\alpha:G\to G$, the probability $p_{\mathbf x}(\alpha,U)$ is zero for every nonempty mutation set $U\subseteq G$.

For each nonnegative integer $m$, write $P^{(m)}_{\mathbf x\to\mathbf 1}$ for the entry of the matrix $P^m$ from $\mathbf x$ to the all-one state $\mathbf 1$, where $P$ is the [transition matrix](../transition-matrix.md). The fixation probabilities

$$\rho_{\mathbf x}=\lim_{m\to\infty}P^{(m)}_{\mathbf x\to\mathbf 1}$$

exist for all states $\mathbf x$. For every [symmetry](../is-symmetry.md) $\sigma$ of the process, put $(\mathbf x_\sigma)_g=x_{\sigma(g)}$. Then $\rho_{\mathbf x}=\rho_{\mathbf x_\sigma}$ for every $\mathbf x$.

In particular, let $\mathbf e_g$ have allele $1$ at $g$ and $0$ elsewhere. If $g$ and $h$ are [equivalent sites](../equivalent.md), meaning that some symmetry sends $g$ to $h$, then $\rho_{\mathbf e_g}=\rho_{\mathbf e_h}$.

## Sources

- Benjamin Allen, "Symmetry in models of natural selection", *Journal of The Royal Society Interface* 20 (2023), 20230306, <https://doi.org/10.1098/rsif.2023.0306>. Numbering as in the preprint arXiv:2307.06495v1, <https://arxiv.org/abs/2307.06495v1>: Sections 2–4, the definition of symmetry, Theorem 1 and Lemma 1.
