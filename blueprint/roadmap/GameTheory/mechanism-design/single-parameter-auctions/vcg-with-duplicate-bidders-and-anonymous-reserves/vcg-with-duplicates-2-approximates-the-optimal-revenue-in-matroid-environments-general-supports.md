# VCG with duplicates 2-approximates the optimal revenue in matroid environments, general supports

In a matroid environment with independent valuations, where each $F_i$ has a density that is continuous and positive on an interval of $[0, \infty)$, possibly unbounded, and a finite mean, assumed here and each $F_i$ is regular, the expected revenue of [VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md) is at least half the expected revenue of every truthful, individually rational mechanism with measurable rules and integrable payments in the original environment. The [bounded-support version](vcg-with-duplicates-2-approximates-the-optimal-revenue-in-matroid-environments.md) is the special case of bounded supports.

## Depends on

- [Duplicated environments and VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md)
- [Single-parameter environments and VCG with reserves](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [VCG with duplicates 2-approximates the optimal revenue in matroid environments](vcg-with-duplicates-2-approximates-the-optimal-revenue-in-matroid-environments.md)
- [Myerson's lemma for single-parameter environments with general supports](../vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments-with-general-supports.md)

## Expansion

With the general-support Myerson lemma, the proofs of the bounded-support lemmas apply unchanged; (C1) uses $\mathbb{E}[\varphi_i(v)] = a_i$ and $\mathbb{E}[\varphi_i(v)\mathbf 1\{v \ge t\}] = t(1 - F_i(t))$, which hold under the finite mean.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 4.2, Theorem 4.4.
