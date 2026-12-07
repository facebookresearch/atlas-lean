# Agreement indicators independent given the rate

At one site of a rates-across-sites model, look at the events that the two leaves of each pair in a set of leaf pairs carry the same state. This page asks when these agreement events are mutually independent, and what conditioning that needs.

Consider the rates-across-sites $r$-state Poisson model on a phylogeny $T$ with tree metric $d$, with i.i.d. site rates $\Lambda_1,\dots,\Lambda_k$ and leaf states $\sigma^i_a$ at site $i$. Given $\Lambda_i$, the states at site $i$ follow the $r$-state Poisson model on the phylogeny $T$ with every edge weight multiplied by $\Lambda_i$. Let $\Upsilon$ be a set of pairs of distinct leaves. The path of a pair $(a,b)$ is the set of edges on the path between $a$ and $b$ in $T$. Let $\pi$ be the uniform distribution on the $r$ states, $q_\infty = \sum_x \pi_x^2$ and $p_\infty = 1 - q_\infty$.

**Proposition.** If the paths of distinct pairs in $\Upsilon$ are edge-disjoint, the indicators $\{\mathbf 1\{\sigma^i_a = \sigma^i_b\}\}_{(a,b)\in\Upsilon}$ at site $i$ are mutually independent conditionally on the site's rate $\Lambda_i$.

Proposition 1 of arXiv:1108.0129v1 prints the independence without conditioning on the rate. Its proof is for a fixed rate, and the source uses it only after conditioning on $\Lambda_i$. Unconditionally the claim fails: the indicators at one site share $\Lambda_i$, and for two edge-disjoint pairs with unit path lengths and non-degenerate $\Lambda_i$ their covariance is $p_\infty^2\operatorname{Var}(e^{-\Lambda_i}) > 0$.

## Expansion

Given $\Lambda_i$, edge-disjoint paths make the indicators functions of disjoint sets of independent edge channels, hence conditionally independent.

## Sources

- Elchanan Mossel, Sebastien Roch, "Identifiability and inference of non-parametric rates-across-sites models on large-scale phylogenies", arXiv (2011). Section 3, Proposition 1 (Independence). <https://doi.org/10.48550/arXiv.1108.0129>. Published version: Journal of Mathematical Biology 67(4) (2013), 767–797, <https://doi.org/10.1007/s00285-012-0571-4>; the locator above refers to the arXiv version.
