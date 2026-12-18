# Good-cover recognition is decidable for 3-sparse codes

There is an algorithm that, given the number of neurons and the list of words of a neural code $\mathcal C$ with $|\sigma|\leq 3$ for every codeword $\sigma$, halts and decides whether $\mathcal C$ is locally good, or equivalently whether it has a good-cover realization.

## Proof sketch

Enumerate the nonempty intersections of maximal codewords and discard those intersections that are already codewords. For each remaining intersection $\sigma$, form its link in the downward closure of $\mathcal C$. Since $\sigma$ contains at least one neuron, any face in its link contains at most two: together they must fit in a word of size at most three. The link is therefore a finite graph, possibly with isolated vertices. Its realization is contractible exactly when the graph is a tree, which one can test by checking connectedness and absence of cycles. Accept exactly when every tested link passes; no other missing face can obstruct local goodness.

## Depends on

- [Sparse neural codes](sparse-neural-codes.md)
- [Locally good neural codes](locally-good-codes.md)
- [Convex and good-cover neural codes](convex-and-good-cover-codes.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Local goodness from missing intersections of maximal codewords](mandatory-codeword-test.md)
- [Local goodness is equivalent to having a good cover](local-goodness-iff-good-cover.md)

## Sources

- Aaron Chen, Florian Frick and Anne Shiu, [*Neural codes, decidability, and a new local obstruction to convexity*](https://doi.org/10.1137/18M1186563), SIAM Journal on Applied Algebra and Geometry 3 (2019), 44–66. [arXiv:1803.11516v2](https://arxiv.org/abs/1803.11516v2), Proposition 4.4 and its proof; Proposition 2.18 (which intersections to test), Theorem 3.13 and Definition 4.1.
