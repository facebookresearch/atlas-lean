# VCG with monopoly reserves 2-approximates the optimal revenue under monotone hazard rates

In a downward-closed [single-parameter environment](single-parameter-environments-and-vcg-with-reserves.md) with independent valuations, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$ and each $F_i$ has a monotone hazard rate, let $r$ be the vector of monopoly prices. Then for every truthful, individually rational mechanism $M$ with measurable rules and integrable payments,

$$2\,\mathbb{E}[\mathrm{VCG}_r(v)] \ge \mathbb{E}[M(v)].$$

## Proof sketch

Let $x$ be the allocation of $\mathrm{VCG}_r$ and $x'$ that of $M$. Every winner of $\mathrm{VCG}_r$ pays at least $r_i \ge a_i$, so by Myerson's lemma $\mathbb{E}[\mathrm{VCG}_r] = \mathbb{E}[\sum_i \varphi_i(v_i) x_i(v)]$, and also $\mathbb{E}[\mathrm{VCG}_r] \ge \mathbb{E}[\sum_i r_i x_i(v)]$. Adding and using $r_i + \varphi_i(v_i) \ge v_i$ for winners, $2\,\mathbb{E}[\mathrm{VCG}_r] \ge \mathbb{E}[\sum_i v_i x_i(v)]$. Let $S^*(v)$ be the winners of $M$ with $\varphi_i(v_i) \ge 0$; they meet their reserves and $S^*$ is feasible by downward closure, so $\sum_i v_i x_i(v) \ge \sum_{S^*} v_i \ge \sum_{S^*} \varphi_i(v_i)$ $\ge \sum_i \varphi_i(v_i) x'_i(v)$, and by Myerson's lemma the expectation of the last sum is at least $\mathbb{E}[M]$.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [Myerson's lemma for single-parameter environments](myersons-lemma-for-single-parameter-environments.md)
- [VCG with reserves is truthful with threshold payments](vcg-with-reserves-is-truthful-with-threshold-payments.md)
- [Under a monotone hazard rate the monopoly price plus the virtual value exceeds the value](under-a-monotone-hazard-rate-the-monopoly-price-plus-the-virtual-value-exceeds-the-value.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.1, Theorem 3.2 and its proof.
