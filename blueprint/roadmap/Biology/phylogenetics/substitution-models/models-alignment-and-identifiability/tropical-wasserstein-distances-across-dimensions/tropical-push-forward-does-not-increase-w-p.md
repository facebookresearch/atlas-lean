# Tropical push-forward does not increase W_p

This page concerns probability measures on a tropical projective torus that are pushed forward by a tropical matrix map to a torus of lower or equal dimension. It asks how the push-forward changes the tropical $p$-Wasserstein distance between two such measures.

**Setting.** The max-plus *tropical semiring* is $\overline{\mathbb{R}}=\mathbb{R}\cup\{-\infty\}$ with $a\boxplus b=\max\{a,b\}$ and $a\odot b=a+b$. The *tropical projective torus* $\mathbb{R}^{n}/\mathbb{R}\mathbf{1}$ identifies $\mathbf{x}\sim\mathbf{x}+a\mathbf{1}$ and carries the *tropical metric*

$$d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})=\max_i(x_i-y_i)-\min_i(x_i-y_i).$$

A tropical matrix $M\in\overline{\mathbb{R}}^{m\times n}$ (each row with a real entry) maps the $n$-torus to the $m$-torus by $(M\mathbf{x})_i=\max_j(M_{ij}+x_j)$. This map is the *tropical matrix map* of $M$. For a probability measure $\alpha$ on the $n$-torus, $M_\ast\alpha$ is its push-forward, $M_\ast\alpha(A)=\alpha(M^{-1}(A))$.

A probability measure $\alpha$ has finite $p$-th moment when $\int d_{\mathrm{tr}}(\mathbf{x}_0,\mathbf{x})^p\,d\alpha(\mathbf{x})<\infty$ for some point $\mathbf{x}_0$. For $p\in[1,\infty)$ and such measures $\alpha,\nu$ on one torus, $W_{\mathrm{tr},p}$ is the $p$-Wasserstein distance for $d_{\mathrm{tr}}$:

$$W_{\mathrm{tr},p}(\alpha,\nu)=\Bigl(\inf_{\pi}\int d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})^p\,d\pi(\mathbf{x},\mathbf{y})\Bigr)^{1/p},$$

the infimum over couplings $\pi$ of $\alpha$ and $\nu$, that is, probability measures on pairs of points whose two marginals are $\alpha$ and $\nu$.

**Proposition.** For every tropical matrix map $M$, every $p\in[1,\infty)$ and all probability measures $\alpha,\nu$ on the $n$-torus with finite $p$-th moments, $W_{\mathrm{tr},p}(M_\ast\alpha,M_\ast\nu)\le W_{\mathrm{tr},p}(\alpha,\nu)$.

## Sources

- Roan Talbut, Daniele Tramontano, Yueqi Cao, Mathias Drton and Anthea Monod, "Probability metrics for tropical spaces of different dimensions", Foundations of Data Science 10 (2026), 158–189, <https://doi.org/10.3934/fods.2026001>; numbering as in arXiv:2307.02846: Proposition 19 and the remark after it.
