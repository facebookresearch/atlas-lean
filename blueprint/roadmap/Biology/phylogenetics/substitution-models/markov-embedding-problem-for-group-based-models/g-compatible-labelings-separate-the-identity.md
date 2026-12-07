# G-compatible labelings separate the identity

This page is about labeling functions on a finite abelian group that are compatible with its discrete Fourier transform, as used in group-based substitution models. It asks how such a labeling can treat the identity element of the group compared with the other elements.

**Setting.** Let $G$ be a finite additive abelian group with identity element $0$, $\mathcal L$ a set of labels and $L : G \to \mathcal L$ a labeling function. Let $K$ be the discrete Fourier transform matrix, $K_{g,h} = \hat g(h)$, where $\hat g$ is the character of $G$ indexed by $g$. $K_{g,:}$ is the row of $K$ indexed by $g$. Let $x_L = (x_{L(g)})_{g}$ be the column vector whose $g$-th component is the indeterminate $x_{L(g)}$. $L$ is **$G$-compatible** if $K$ and $K^{-1}$ preserve its symmetries: $K_{g,:}x_L = K_{h,:}x_L$ and $(K^{-1})_{g,:}x_L = (K^{-1})_{h,:}x_L$ whenever $L(g) = L(h)$.

**Lemma.** Let $L$ be $G$-compatible. Then $L(0) \ne L(g)$ for every $g \ne 0$, so a $G$-compatible labeling never gives the identity element the label of another element.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Ardiyansyah, D. Kosta, K. Kubjas, "The model-specific Markov embedding problem for symmetric group-based models", Journal of Mathematical Biology 83 (2021) 33, Lemma 5, <https://doi.org/10.1007/s00285-021-01656-5>, PMCID PMC8429190.
