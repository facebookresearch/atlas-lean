# Local goodness is equivalent to having a good cover

A neural code $\mathcal C$ on finitely many neurons is locally good if and only if some family of open sets in a Euclidean space [realizes](realizes.md) $\mathcal C$ and every nonempty intersection of one or more of those sets is contractible. The empty codeword records a point of the stimulus space outside all the sets; it does not require the whole stimulus space to be contractible.

## Proof sketch

In a good-cover realization, a missing nonempty face $\sigma$ has no region of its own: the other sets cover the intersection indexed by $\sigma$. The nerve of their intersections with it is the link of $\sigma$. The nerve theorem makes this link homotopy equivalent to that contractible intersection, so it gives no local obstruction.

Conversely, Chen, Frick and Shiu take the relative interior of each nonempty codeword's face and assign it to the neurons of that word. For a locally good code, all nonempty intersections in this realization are contractible (Proposition 3.2). Their open-set construction preserves these intersection homotopy types and realizes the nonempty words (Proposition 3.10). Remark 2.5 handles whether the empty word is present.

## Depends on

- [Neural codes](neural-codes-and-their-realizations.md)
- [Realization of a neural code](realizes.md)
- [Locally good neural codes](locally-good-codes.md)
- [Convex and good-cover neural codes](convex-and-good-cover-codes.md)

## Proof depends on

- [Nerve theorem for good covers](../../../Topology/algebraic-topology/topological-data-analysis/persistence-stability-and-filtrations/nerve-theorem.md)

## Sources

- Aaron Chen, Florian Frick and Anne Shiu, [*Neural codes, decidability, and a new local obstruction to convexity*](https://doi.org/10.1137/18M1186563), SIAM Journal on Applied Algebra and Geometry 3 (2019), 44–66. [arXiv:1803.11516v2](https://arxiv.org/abs/1803.11516v2), Theorem 3.13 and its proof; Definition 2.3, Remark 2.5 and Propositions 2.13, 2.15, 3.2 and 3.10.
