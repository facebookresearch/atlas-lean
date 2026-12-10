# Tropical push-forward keeps finite p-th moments

This page concerns probability measures on a tropical projective torus that are pushed forward by a tropical matrix map to another tropical projective torus. It asks whether the push-forward of a measure with finite $p$-th moment again has finite $p$-th moment.

**Setting.** The max-plus *tropical semiring* is $\overline{\mathbb{R}}=\mathbb{R}\cup\{-\infty\}$ with $a\boxplus b=\max\{a,b\}$ and $a\odot b=a+b$. The *tropical projective torus* $\mathbb{R}^{n}/\mathbb{R}\mathbf{1}$ identifies $\mathbf{x}\sim\mathbf{x}+a\mathbf{1}$ and carries the *tropical metric*

$$d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})=\max_i(x_i-y_i)-\min_i(x_i-y_i).$$

A tropical matrix $M\in\overline{\mathbb{R}}^{m\times n}$ (each row with a real entry) maps the $n$-torus to the $m$-torus by $(M\mathbf{x})_i=\max_j(M_{ij}+x_j)$. This map is the *tropical matrix map* of $M$. For a probability measure $\nu$ on the $n$-torus, $M_\ast\nu$ is its push-forward, $M_\ast\nu(A)=\nu(M^{-1}(A))$. For $p\in[1,\infty)$, a probability measure $\nu$ on a torus has finite $p$-th moment when $\int d_{\mathrm{tr}}(\mathbf{x}_0,\mathbf{x})^p\,d\nu(\mathbf{x})<\infty$ for some point $\mathbf{x}_0$ of that torus.

**Corollary.** Let $M$ be a tropical matrix map, $p\in[1,\infty)$ and $\nu$ a probability measure on the $n$-torus with finite $p$-th moment. Then $M_\ast\nu$ has finite $p$-th moment on the $m$-torus, so push-forwards keep finite $p$-th moments.

## Sources

- Roan Talbut, Daniele Tramontano, Yueqi Cao, Mathias Drton and Anthea Monod, "Probability metrics for tropical spaces of different dimensions", Foundations of Data Science 10 (2026), 158–189, <https://doi.org/10.3934/fods.2026001>; numbering as in arXiv:2307.02846: Corollary 21.
