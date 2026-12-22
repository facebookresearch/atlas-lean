# Universal Bayes consistency in metric spaces via nearest-neighbor compression

A nearest-neighbor sample-compression rule is strongly universally Bayes consistent in every essentially separable metric space, a class where ordinary k-NN can fail.

**Theorem (Hanneke–Kontorovich–Sabato–Weiss).** Let $(\mathcal X,\rho)$ be a metric space with its Borel $\sigma$-algebra and $(X,Y)\in\mathcal X\times\{0,1\}$ with any distribution. Call $\mathcal X$ essentially separable if every probability measure on it is concentrated on a separable subset. Then:

1. there is a learning rule (OptiNet, a 1-NN rule on a data-dependent compressed sub-sample selected by margin and a sample-compression generalization bound) that is strongly universally Bayes consistent, $L(g_n)\to L^*$ almost surely for every distribution, whenever $\mathcal X$ is essentially separable;
2. a metric space admits some universally Bayes consistent rule if and only if it is essentially separable;
3. there are separable (infinite-dimensional) metric spaces in which the $k$-NN rule is not universally consistent for any choice $k_n$, while OptiNet is.

## Expansion

Define sample-compression schemes and their generalization bounds, and the 1-NN classifier on a $\gamma$-net of the sample with majority labels. Prove a compression-based bound for the net classifier's risk and select the scale $\gamma$ by minimizing the bound. Show approximation: for every distribution on a separable set and every $\varepsilon$, some scale gives a net classifier with risk within $\varepsilon$ of $L^*$. For part 2 use a measurable-cardinal argument; for part 3 exhibit the Preiss-type construction where Lebesgue differentiation fails.

## Depends on

- [Littlestone-Warmuth compression bound in the realizable setting](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-compression-schemes/realizable-compression-bound.md)

## Proof depends on

- [Littlestone-Warmuth compression bound in the realizable setting](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-compression-schemes/realizable-compression-bound.md)

## Sources

- S. Hanneke, A. Kontorovich, S. Sabato and R. Weiss, *Universal Bayes consistency in metric spaces*, Annals of Statistics 49(4) (2021), main theorems. <https://doi.org/10.1214/20-AOS2029>
