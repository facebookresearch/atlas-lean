# Universal Bayes consistency in metric spaces via nearest-neighbor compression

A nearest-neighbor sample-compression rule is strongly universally Bayes consistent in every essentially separable metric space, a class where ordinary k-NN can fail.

**Theorem (Hanneke–Kontorovich–Sabato–Weiss).** Let $(\mathcal X,\rho)$ be a metric space with its Borel $\sigma$-algebra and $(X,Y)\in\mathcal X\times\{0,1\}$ with any distribution. Call $\mathcal X$ essentially separable if every probability measure on it is concentrated on a separable subset. Then:

1. there is a learning rule (OptiNet, a 1-NN rule on a data-dependent compressed sub-sample selected by margin and a sample-compression generalization bound) that is strongly universally Bayes consistent, $L(g_n)\to L^*$ almost surely for every distribution, whenever $\mathcal X$ is essentially separable;
2. a metric space admits some universally Bayes consistent rule if and only if it is essentially separable;
3. there are separable (infinite-dimensional) metric spaces in which the $k$-NN rule is not universally consistent for any choice $k_n$, while OptiNet is.

## Expansion


The compression and OptiNet pages specify how to encode the relabeled net and choose its scale. The bound page states the uniform risk guarantee and its sublinear-size limit; the missing-mass page defines the coverage term used in the consistency proof. To finish the proof, develop the compression-bound argument, control the missing mass and fixed-scale net size, and use Lipschitz approximation to obtain a fixed-scale candidate whose bound is near Bayes risk, then pass to the selected scale and almost-sure convergence. The measurable-cardinal necessity argument and the Preiss-type counterexample for k-NN also remain.

## Depends on

- [Littlestone-Warmuth compression bound in the realizable setting](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-compression-schemes/realizable-compression-bound.md)
- [Two-index nearest-neighbor sample compression](two-index-nearest-neighbor-sample-compression.md)
- [OptiNet scale selection for nearest-neighbor classification](optinet-scale-selection.md)

## Proof depends on

- [Littlestone-Warmuth compression bound in the realizable setting](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-compression-schemes/realizable-compression-bound.md)
- [Agnostic generalization bound for two-index nearest-neighbor compression](agnostic-two-index-compression-bound.md)
- [Fixed-radius missing mass of a sample](fixed-radius-missing-mass.md)

## Sources

- S. Hanneke, A. Kontorovich, S. Sabato and R. Weiss, *Universal Bayes consistency in metric spaces*, Annals of Statistics 49(4) (2021), main theorems. <https://doi.org/10.1214/20-AOS2029>
