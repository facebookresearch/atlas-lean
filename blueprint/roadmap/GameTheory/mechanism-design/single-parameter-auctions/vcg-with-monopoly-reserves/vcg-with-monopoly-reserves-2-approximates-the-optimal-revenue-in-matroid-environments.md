# VCG with monopoly reserves 2-approximates the optimal revenue in matroid environments

In a matroid environment with independent valuations, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$ and each $F_i$ is regular, let $r$ be the vector of monopoly prices. Then $2\,\mathbb{E}[\mathrm{VCG}_r(v)] \ge \mathbb{E}[M(v)]$ for every truthful, individually rational mechanism $M$ with measurable rules and integrable payments.

## Proof sketch

Every winner of $\mathrm{VCG}_r$ pays at least its reserve, which is at least $a_i$. Combine the commensurability of $\mathrm{VCG}_r$ with the virtual-surplus maximizer $W'$ and the half-virtual-surplus bound with the upper bound $\mathbb{E}[\sum_{W'} \varphi_i] \ge \mathbb{E}[M]$.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [Commensurate mechanisms earn half the virtual surplus](commensurate-mechanisms-earn-half-the-virtual-surplus.md)
- [VCG with monopoly reserves is commensurate with virtual-surplus maximization in matroids](vcg-with-monopoly-reserves-is-commensurate-with-virtual-surplus-maximization-in-matroids.md)
- [VCG with reserves is truthful with threshold payments](vcg-with-reserves-is-truthful-with-threshold-payments.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.2, Theorem 3.7.
