# Curvature bound for regularized ideal weights

Let $X$ be a connected compact complex manifold of dimension $n\ge1$ and $(L,h)$ a holomorphic line bundle with smooth metric and $\omega=i\Theta_{L,h}>0$. For a nonempty proper closed reduced analytic subvariety $Y$, choose sections $t_j$ of $L^a$ for some $a\ge1$ with common zero set $Y$. Such a finite family exists. Set $R=\sum_j|t_j|_{h^a}^2$ and give $K_X^{-1}$ the metric induced by $\omega$, where $K_X$ is the bundle of holomorphic top forms.

On $F_k=L^k\otimes K_X^{-1}$ multiply the squared product norm by $(R+\delta)^{-n}$ for $0<\delta\le1$, obtaining a metric $H_{k,\delta}$. There is a constant $B\ge0$, independent of $k$ and $\delta$, such that

$$i\Theta_{F_k,H_{k,\delta}}\ge (k-na-B)\omega.$$

In particular the lower bound is at least $\omega$ for all sufficiently large $k$, uniformly in $\delta$.

## Depends on

- [Hermitian holomorphic line bundles in local frames](hermitian-lines.md)
- [Hermitian and Kähler manifolds](../../hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Kähler identities for bundle-valued forms](../../birational-geometry/l2-extension-and-currents/bundle-valued-kahler-identities.md), for the curvature and the Chern connection.

## Proof depends on

- [Kodaira embedding theorem](../../hodge-theory/kahler-hodge-theory/kodaira-embedding-theorem.md), for projectivity and ampleness.
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for GAGA, Serre vanishing, global generation and finiteness.
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), applied to the vector of local coefficients and its derivative.

## Expansion

Check the factor of two in the source's metric convention. Use global sections of the twisted ideal to cut out $Y$. In a frame of squared norm $e^{-\phi}$, write $R+\delta=e^{-a\phi}(\sum_j|f_j|^2+\delta e^{a\phi})$. Show that the logarithm of the parenthesis is plurisubharmonic by differentiating on complex lines. Bound the fixed curvature of $K_X^{-1}$ below by compactness.

## Sources

- Shouwu Zhang, *Positive Line Bundles on Arithmetic Varieties*, for the extension problem. This auxiliary statement uses the squared metric for curvature.
