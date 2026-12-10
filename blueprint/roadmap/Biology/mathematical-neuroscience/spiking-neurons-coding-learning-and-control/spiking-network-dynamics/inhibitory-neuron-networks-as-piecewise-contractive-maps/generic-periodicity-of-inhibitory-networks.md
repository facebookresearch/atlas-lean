# Generic periodicity of inhibitory networks

This page is about networks of three or more inhibitory neurons, modelled by their post-spike return maps. The question is how such a network typically spikes in the long run, when genericity is taken in the space of all return maps that have the properties of an inhibitory network.

**Generalized networks (end of Section 2).** Let $n \ge 3$ and let $B^+ \subset \mathbb{R}^n$ be a set homeomorphic to a compact $(n-1)$-ball. A map $F : B^+ \to B^+$ **models a generalized network of $n$ inhibitory neurons** if it has three properties:

1. $F$ is piecewise continuous: there is a finite partition $\mathcal{P} = \{B_i^+\}_{1 \le i \le n}$ of $B^+$ into compact sets homeomorphic to compact $(n-1)$-balls with pairwise disjoint interiors, and continuous maps $f_i : B_i^+ \to B^+$ with $F(V) = \{f_i(V) : V \in B_i^+\}$. So $F$ is multi-defined on the separation line $S = \bigcup_{i \ne j} B_i^+ \cap B_j^+$.
2. $F$ is injective on each piece and has the separation property: $f_i(B_i^+) \cap f_j(B_j^+) = \emptyset$ for all $i \ne j$.
3. $F$ is uniformly, but not infinitely, contractive on each piece: there are a metric $\mathrm{dist}$ on $B^+$ and constants $0 < \sigma < \lambda < 1$ with $\sigma\,\mathrm{dist}(V,W) \le \mathrm{dist}(f_i(V), f_i(W)) \le \lambda\,\mathrm{dist}(V,W)$ for all $V, W \in B_i^+$. The rate $\lambda_F = \lambda$ is a uniform contraction rate of $F$.

The return map of a network of $n$ pacemaker neurons with instantaneous all-to-all inhibition, under the source's large-dissipation hypotheses, sends the state just after one spike to the state just after the next spike, and it has these three properties. The genericity below is taken among all generalized networks, not only among networks given by such physical parameters.

**Topology.** Let $\varepsilon > 0$. A generalized network $G = \{g_i : A_i \to B^+\}$ on a partition $\mathcal{Q} = \{A_i\}$ with the same number of pieces is an $\varepsilon$-perturbation of $F$ if $\max_i \max_{x \in B_i^+ \cap A_i} \mathrm{dist}(g_i(x), f_i(x)) < \varepsilon$, $|\lambda_F - \lambda_G| < \varepsilon$, and $d(\mathcal{P}, \mathcal{Q}) < \varepsilon$. Here $d(\mathcal{P}, \mathcal{Q})$ is the maximum Hausdorff distance between corresponding pieces. A property is **topologically generic** if it holds for an open and dense set of generalized networks in this topology. Small perturbations of the network structure are $\varepsilon$-perturbations of its map for small $\varepsilon$.

**Spiking behaviour.** An orbit of $F$ is a sequence $(x_k)_{k \ge 0}$ in $B^+$ with $x_{k+1} \in F(x_k)$, a sequence of post-spike states. A point $x$ is periodic of period $p$ if $p \ge 1$ is the first integer with $x \in F^p(x)$. The periodic orbits that attract orbits are the limit cycles. The network has periodic spiking behaviour if the limit set of its orbits is the union of only finitely many limit cycles. These limit cycles persist if, for every $\varepsilon^* > 0$, there is $\varepsilon > 0$ such that every $\varepsilon$-perturbation has the same number of limit cycles, with the same periods, each at Hausdorff distance less than $\varepsilon^*$ from a limit cycle of $F$.

**Theorem.** In the space of generalized networks of $n \ge 3$ inhibitory neurons, with the topology above, a topologically generic network of three or more inhibitory neurons has periodic spiking behaviour, with finitely many limit cycles that persist under small perturbations of the network structure.

## Sources

- E. Catsigeras, A. Rovella and R. Budelli, "Contractive piecewise continuous maps modeling networks of inhibitory neurons", *International Journal of Pure and Applied Mathematics* 61(4) (2010), 381–407. Preprint version: arXiv:0805.2695 (2008), Abstract and Section 1 (Introduction), <https://doi.org/10.48550/arXiv.0805.2695>.
