# Tropical matrix maps are non-expansive

This page concerns maps between tropical projective tori that are given by tropical matrices. It asks how such a map changes the tropical distance between two points.

**Setting.** The max-plus *tropical semiring* is $\overline{\mathbb{R}}=\mathbb{R}\cup\{-\infty\}$ with $a\boxplus b=\max\{a,b\}$ and $a\odot b=a+b$. The *tropical projective torus* $\mathbb{R}^{n}/\mathbb{R}\mathbf{1}$ identifies $\mathbf{x}\sim\mathbf{x}+a\mathbf{1}$ and carries the *tropical metric*

$$d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})=\max_i(x_i-y_i)-\min_i(x_i-y_i).$$

The same formula defines $d_{\mathrm{tr}}$ on the $m$-torus $\mathbb{R}^{m}/\mathbb{R}\mathbf{1}$. A tropical matrix $M\in\overline{\mathbb{R}}^{m\times n}$ (each row with a real entry) maps the $n$-torus to the $m$-torus by $(M\mathbf{x})_i=\max_j(M_{ij}+x_j)$. This map is the *tropical matrix map* of $M$. In the statement, $\mathbf{x}$ and $\mathbf{y}$ are any two points of the $n$-torus.

**Proposition.** Every tropical matrix map is non-expansive: $d_{\mathrm{tr}}(M\mathbf{x},M\mathbf{y})\le d_{\mathrm{tr}}(\mathbf{x},\mathbf{y})$.

## Expansion

Non-expansiveness follows by comparing the maximizing indices in the rows realizing the tropical distance.

## Sources

- Roan Talbut, Daniele Tramontano, Yueqi Cao, Mathias Drton and Anthea Monod, "Probability metrics for tropical spaces of different dimensions", Foundations of Data Science 10 (2026), 158–189, <https://doi.org/10.3934/fods.2026001>; numbering as in arXiv:2307.02846: Proposition 9.
