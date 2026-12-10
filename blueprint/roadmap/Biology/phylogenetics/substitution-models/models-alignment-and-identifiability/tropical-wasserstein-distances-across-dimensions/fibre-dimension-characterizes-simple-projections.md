# Fibre dimension characterizes simple projections

This page asks which tropical matrices from a higher-dimensional tropical projective torus to a lower-dimensional one have fibres of one consistent dimension. The semi-orthogonal projections used for Euclidean Wasserstein distances across dimensions have this property.

**Setting.** The max-plus *tropical semiring* is $\overline{\mathbb{R}}=\mathbb{R}\cup\{-\infty\}$ with $a\boxplus b=\max\{a,b\}$ and $a\odot b=a+b$. The *tropical projective torus* $\mathbb{R}^{n}/\mathbb{R}\mathbf{1}$ identifies $\mathbf{x}\sim\mathbf{x}+a\mathbf{1}$. A tropical matrix $M\in\overline{\mathbb{R}}^{m\times n}$ (each row with a real entry) maps the $n$-torus to the $m$-torus by $(M\mathbf{x})_i=\max_j(M_{ij}+x_j)$. For $n>m$, $M$ is a **simple projection** if each column has at most one real entry, so that $(M\mathbf{x})_i=\max_{j\in J_i}(M_{ij}+x_j)$ over disjoint non-empty index sets $J_i$.

The *fibre* of $M$ at a point $\mathbf{y}$ of the $m$-torus is $M^{-1}(\mathbf{y})=\{\mathbf{x}\text{ in the }n\text{-torus}: M\mathbf{x}=\mathbf{y}\}$. The *type* of a point $\mathbf{x}$ is the tuple $S=(S_1,\dots,S_n)$, where $S_j$ is the set of rows $i$ for which the maximum in $(M\mathbf{x})_i$ is attained at $M_{ij}+x_j$. For a type $S$, $X_S$ is the polyhedron of points whose type contains $S$ entry by entry. These polyhedra form a cell decomposition of the $n$-torus. The *cells* of the fibre $M^{-1}(\mathbf{y})$ are the polyhedra $M^{-1}(\mathbf{y})\cap X_S$. A *maximal cell* is one that is not contained in another cell of the fibre.

**Lemma.** $M$ is a simple projection if and only if every maximal cell of every fibre $M^{-1}(\mathbf{y})$ has dimension $n-m$.

## Sources

- Roan Talbut, Daniele Tramontano, Yueqi Cao, Mathias Drton and Anthea Monod, "Probability metrics for tropical spaces of different dimensions", Foundations of Data Science 10 (2026), 158–189, <https://doi.org/10.3934/fods.2026001>; numbering as in arXiv:2307.02846: Lemma 16.
