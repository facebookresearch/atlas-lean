# VCG with duplicates 2-approximates the optimal revenue in matroid environments

In a matroid environment with independent valuations, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$ and each $F_i$ is regular, the expected revenue of [VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md) is at least half the expected revenue of every truthful, individually rational mechanism with measurable rules and integrable payments in the original environment.

## Proof sketch

A winner of VCG with duplicates pays at least its partner's value, so at least the lowest value of its distribution. The half-virtual-surplus bound for commensurate mechanisms, applied in the duplicated environment, where $W'$ is a feasible set, gives $2\,\mathbb{E}[\mathrm{VCG}] \ge \mathbb{E}[\sum_{W'} \varphi_i]$, and this is at least the revenue of every truthful, individually rational mechanism in the original environment, as in the matroid result for monopoly reserves.

## Depends on

- [Duplicated environments and VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md)
- [Single-parameter environments and VCG with reserves](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [VCG with duplicates is commensurate with virtual-surplus maximization in matroids](vcg-with-duplicates-is-commensurate-with-virtual-surplus-maximization-in-matroids.md)
- [Commensurate mechanisms earn half the virtual surplus](../vcg-with-monopoly-reserves/commensurate-mechanisms-earn-half-the-virtual-surplus.md)
- [VCG with monopoly reserves is commensurate with virtual-surplus maximization in matroids](../vcg-with-monopoly-reserves/vcg-with-monopoly-reserves-is-commensurate-with-virtual-surplus-maximization-in-matroids.md)
- [A VCG winner pays at least the value of a bidder it could be swapped for](../vcg-with-monopoly-reserves/a-vcg-winner-pays-at-least-the-value-of-a-bidder-it-could-be-swapped-for.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 4.2, Theorem 4.4 and footnote 2.
