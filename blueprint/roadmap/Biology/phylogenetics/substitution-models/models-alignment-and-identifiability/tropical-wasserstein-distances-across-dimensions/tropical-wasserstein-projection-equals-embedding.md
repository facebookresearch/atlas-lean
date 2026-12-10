# Tropical Wasserstein projection equals embedding

Distributions of phylogenetic trees on different leaf sets live in tropical projective tori of different dimensions. This page compares two ways to measure the distance between such measures through simple projections. One way projects the higher-dimensional measure down. The other way embeds the lower-dimensional measure up.

**Setting.** The max-plus *tropical semiring* is $\overline{\mathbb{R}}=\mathbb{R}\cup\{-\infty\}$ with $a\boxplus b=\max\{a,b\}$ and $a\odot b=a+b$. The *tropical projective torus* $\mathbb{R}^{n}/\mathbb{R}\mathbf{1}$ identifies $\mathbf{x}\sim\mathbf{x}+a\mathbf{1}$ and carries the *tropical metric*

$$d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})=\max_i(x_i-y_i)-\min_i(x_i-y_i).$$

Spaces of phylogenetic trees with $N$ leaves embed in $\mathbb{R}^{N(N-1)/2}/\mathbb{R}\mathbf{1}$ as the vectors of pairwise leaf distances that satisfy the four-point condition. So distributions of trees on *different* leaf sets live in tori of different dimensions.

A tropical matrix $M\in\overline{\mathbb{R}}^{m\times n}$ (each row with a real entry) acts by $(M\mathbf{x})_i=\max_j(M_{ij}+x_j)$. For $n>m$, $M$ is a **simple projection** if each column has at most one real entry, so that $(M\mathbf{x})_i=\max_{j\in J_i}(M_{ij}+x_j)$ over disjoint non-empty index sets $J_i$. For a probability measure $\alpha$ on the $n$-torus, $M_\ast\alpha(A)=\alpha(M^{-1}(A))$ is its push-forward.

A measure $\alpha$ has finite $p$-th moment when $\int d_{\mathrm{tr}}(\mathbf{x}_0,\mathbf{x})^p\,d\alpha(\mathbf{x})<\infty$ for some point $\mathbf{x}_0$. For such measures on one torus, $W_{\mathrm{tr},p}$ is the $p$-Wasserstein distance for $d_{\mathrm{tr}}$, $W_{\mathrm{tr},p}(\alpha,\nu)=\bigl(\inf_\pi\int d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})^p\,d\pi(\mathbf{x},\mathbf{y})\bigr)^{1/p}$, with the infimum over couplings $\pi$ of $\alpha$ and $\nu$. For probability measures $\mu$ on the $m$-torus and $\nu$ on the $n$-torus with finite $p$-th moments, define

$$W^-_{\mathrm{tr},p}(\mu,\nu)=\inf_{M}W_{\mathrm{tr},p}(\mu,M_\ast\nu),\qquad W^+_{\mathrm{tr},p}(\mu,\nu)=\inf\{W_{\mathrm{tr},p}(\alpha,\nu): M_\ast\alpha=\mu\},$$

with infima over simple projections $M$ (projection versus embedding).

**Theorem.** For $p\in[1,\infty)$, $W^-_{\mathrm{tr},p}(\mu,\nu)=W^+_{\mathrm{tr},p}(\mu,\nu)<\infty$.

## Expansion

The inequality $W^-\le W^+$ is immediate from non-expansiveness: if $M_\ast\alpha=\mu$ then $W(\mu,M_\ast\nu)\le W(\alpha,\nu)$. For the converse, a simple projection with equidimensional fibres admits a homeomorphism $f_M$ of the $n$-torus onto the product of the $m$-torus with the fibre over $\mathbf{0}$. Its inverse satisfies $d_{\mathrm{tr}}\bigl(f_M^{-1}(\mathbf{x},\mathbf{y}),f_M^{-1}(\mathbf{z},\mathbf{y})\bigr)=d_{\mathrm{tr}}(\mathbf{x},\mathbf{z})$ for a common fibre coordinate $\mathbf{y}$. Given a near-optimal coupling of $\mu$ and $M_\ast\nu$, the gluing lemma lifts it to a coupling of $\nu$ with some $\alpha$ satisfying $M_\ast\alpha=\mu$ at no extra transport cost. This mirrors the Euclidean equivalence of projection and embedding Wasserstein distances under semi-orthogonal maps. For tree data, whether the optimal simple projection can be taken to map tree space into tree space is left open. The distance is computed in practice by optimizing over simple projections and applied to influenza tree samples.

## Sources

- Roan Talbut, Daniele Tramontano, Yueqi Cao, Mathias Drton and Anthea Monod, "Probability metrics for tropical spaces of different dimensions", Foundations of Data Science 10 (2026), 158–189, <https://doi.org/10.3934/fods.2026001>; numbering as in arXiv:2307.02846: Theorem 22.
