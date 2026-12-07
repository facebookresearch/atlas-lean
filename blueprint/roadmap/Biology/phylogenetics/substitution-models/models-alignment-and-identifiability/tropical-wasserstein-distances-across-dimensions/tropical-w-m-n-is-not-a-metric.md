# Tropical W(m,n) is not a metric

This page concerns the common value of the tropical projection and embedding Wasserstein distances between measures on tropical projective tori of different dimensions. It asks whether this value behaves like a metric, that is, whether it can vanish for two different measures.

**Setting.** The max-plus *tropical semiring* is $\overline{\mathbb{R}}=\mathbb{R}\cup\{-\infty\}$ with $a\boxplus b=\max\{a,b\}$ and $a\odot b=a+b$. The *tropical projective torus* $\mathbb{R}^{n}/\mathbb{R}\mathbf{1}$ identifies $\mathbf{x}\sim\mathbf{x}+a\mathbf{1}$ and carries the *tropical metric*

$$d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})=\max_i(x_i-y_i)-\min_i(x_i-y_i).$$

A tropical matrix $M\in\overline{\mathbb{R}}^{m\times n}$ (each row with a real entry) acts by $(M\mathbf{x})_i=\max_j(M_{ij}+x_j)$. For $n>m$, $M$ is a **simple projection** if each column has at most one real entry. For a probability measure $\alpha$ on the $n$-torus, $M_\ast\alpha(A)=\alpha(M^{-1}(A))$ is its push-forward. A measure $\alpha$ has finite $p$-th moment when $\int d_{\mathrm{tr}}(\mathbf{x}_0,\mathbf{x})^p\,d\alpha(\mathbf{x})<\infty$ for some point $\mathbf{x}_0$. For such measures on one torus, $W_{\mathrm{tr},p}(\alpha,\nu)=\bigl(\inf_\pi\int d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})^p\,d\pi(\mathbf{x},\mathbf{y})\bigr)^{1/p}$ is the $p$-Wasserstein distance for $d_{\mathrm{tr}}$, with the infimum over couplings $\pi$ of $\alpha$ and $\nu$.

For probability measures $\mu$ on the $m$-torus and $\nu$ on the $n$-torus with finite $p$-th moments, define

$$W^-_{\mathrm{tr},p}(\mu,\nu)=\inf_{M}W_{\mathrm{tr},p}(\mu,M_\ast\nu),\qquad W^+_{\mathrm{tr},p}(\mu,\nu)=\inf\{W_{\mathrm{tr},p}(\alpha,\nu): M_\ast\alpha=\mu\},$$

with infima over simple projections $M$. For $p\in[1,\infty)$ these two values agree, see [Tropical Wasserstein projection equals embedding](tropical-wasserstein-projection-equals-embedding.md). $W^{m,n}_{\mathrm{tr},p}(\mu,\nu)$ denotes their common value. A metric would vanish only on a pair of identical measures, but here $\mu$ and $\nu$ live on tori of different dimensions.

**Proposition.** For $p\in[1,\infty)$, the common value $W^{m,n}_{\mathrm{tr},p}$ is not a metric: it vanishes whenever $\mu=M_\ast\nu$ for a simple projection $M$ (take $M$ in the infimum defining $W^-_{\mathrm{tr},p}$).

## Sources

- Roan Talbut, Daniele Tramontano, Yueqi Cao, Mathias Drton and Anthea Monod, "Probability metrics for tropical spaces of different dimensions", Foundations of Data Science 10 (2026), 158–189, <https://doi.org/10.3934/fods.2026001>; numbering as in arXiv:2307.02846: Remark 24.
