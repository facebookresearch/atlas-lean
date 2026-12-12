# Local goodness from missing intersections of maximal codewords

Let $\mathcal C$ be a finite neural code and $K=\Delta(\mathcal C)$ its downward closure. The code is locally good exactly when it contains every mandatory nonempty face of $K$, that is, every nonempty face with noncontractible link. Equivalently, one can restrict the test to intersections of maximal codewords: for each nonempty intersection $\sigma$ of one or more maximal codewords, either $\sigma\in\mathcal C$ or the geometric realization of $\operatorname{Lk}_{\sigma}(K)$ is contractible. The empty face itself is not tested.

## Proof sketch

A nonempty face is mandatory precisely when its link is not contractible. Why do intersections of maximal words suffice? For a face $\sigma$, intersect all facets of $K$ that contain it. If that intersection strictly contains $\sigma$, any vertex in the difference is a cone point of its link. Such a link is contractible. Every mandatory nonempty face is therefore an intersection of facets, and the facets of $K$ are exactly the maximal words of $\mathcal C$. The mandatory-codeword criterion requires membership for these faces, not contractibility of the links of words already in the code.

## Depends on

- [Locally good neural codes](locally-good-codes.md)
- [Neural codes and their realizations](neural-codes-and-their-realizations.md)
- [Link](../rational-homology-of-simplicial-complexes/link.md)
- [Contractible space](../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)

## Proof depends on

## Sources

- Aaron Chen, Florian Frick and Anne Shiu, [*Neural codes, decidability, and a new local obstruction to convexity*](https://doi.org/10.1137/18M1186563), SIAM Journal on Applied Algebra and Geometry 3 (2019), 44–66. [arXiv:1803.11516v2](https://arxiv.org/abs/1803.11516v2), Remark 2.5, Definition 2.9 and the sentence following it, Definition 2.17, Proposition 2.18 and the proof of Proposition 4.4.
- Carina Curto et al., [*What makes a neural code convex?*](https://doi.org/10.1137/16M1073170), SIAM Journal on Applied Algebra and Geometry 1 (2017), 222–238. [arXiv:1508.00150v4](https://arxiv.org/abs/1508.00150v4), Corollary 4.6 (links away from intersections of facets) and Proposition 4.8 (absence of local obstructions).
