# Farach-Kannan efficient inversion of evolution

Evolution can be inverted efficiently: from polynomially many samples of the Cavender–Farris model on an unknown tree, one can construct a tree model whose leaf distribution is close in variation distance to the true one.

Let $T$ be an unknown tree with $n$ leaves carrying the two-state symmetric (Cavender–Farris) model with edge flip probabilities $p_e\in(0,\tfrac12)$. Samples are i.i.d. leaf configurations; fix $\varepsilon,\eta\in(0,1)$. The source measures error by the variation distance $\sum_x\lvert P(x)-Q(x)\rvert$, which is twice the total variation distance.

**Theorem (Farach–Kannan, 1999).** Under the hypotheses above there is an algorithm that, from a number of samples polynomial in $n$, $1/\varepsilon$ and $\log(1/\eta)$ and in time polynomial in the same quantities, outputs with probability at least $1-\eta$ a Cavender–Farris tree model $(\widehat T,\widehat p)$ with

$$
\lVert P_{\widehat T,\widehat p}-P_{T,p}\rVert_{\mathrm{TV}}\le\varepsilon .
$$

The construction estimates pairwise correlations, converts them to additive distances where they are informative, and fits a tree metric by an approximation algorithm for tree and ultrametric fitting.

## Depends on

None.

## Proof depends on

- [Farach-Kannan-Warnow optimal L-infinity ultrametric fitting](../../algorithms-on-phylogenetic-networks/combinatorial-tree-and-network-algorithms/farach-kannan-warnow-linf-ultrametric-fitting.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cavender-Farris model and the distribution-learning notion of inverting evolution.
2. Distance estimation and ultrametric/tree metric approximation from samples.
3. Variation-distance guarantee and polynomial sample bounds.

## Sources

- [M. Farach and S. Kannan, *Efficient algorithms for inverting evolution*, Journal of the ACM (1999)](https://doi.org/10.1145/320211.320212)
