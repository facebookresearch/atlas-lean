# DS dimension characterizes multiclass PAC learnability

For a class $H$ of functions from $X$ to an arbitrary (possibly infinite) label set, in the realizable PAC model with
0-1 loss, the DS dimension of $H$ is the largest $d$ such that some $d$-tuple of points is DS-shattered: the
projection of $H$ onto it contains a $d$-dimensional pseudo-cube (a finite nonempty set of label vectors in which
every vector has, in every coordinate, a neighbour differing in exactly that coordinate). Then $H$ is PAC
learnable if and only if its DS dimension is finite (Brukhim, Carmon, Dinur, Moran and Yehudayoff). Finiteness of
the Natarajan dimension does not suffice in general: there are classes with Natarajan dimension $1$ that are
not learnable.

## Depends on

- [Learners and proper outputs for a general loss](agnostic-pac-learning-and-uniform-convergence/learners-and-proper-outputs.md)
- [Proper and improper PAC learners and sample complexity](replicable-private-and-universal-learning/universal-multiclass-and-partial-learning/improper-learning-and-multiclass-separations/proper-and-improper-pac-sample-complexity.md)
- [The realizable distribution family](occam-bound-for-consistent-learners/realizable-family.md)
- [The 0-1 loss as an abstract loss](risk-of-the-0-1-loss/zero-one-loss.md)
- [k-pseudo-cubes and the k-DS dimension](replicable-private-and-universal-learning/universal-multiclass-and-partial-learning/list-learning-and-multiclass-pseudo-cubes/k-pseudo-cube.md)
- [Natarajan dimension at most d](sample-complexity-and-combinatorial-dimensions/natarajan-dimension-and-the-natarajan-lemma/ndim-le.md)

## Proof depends on

- [Quantitative multiclass PAC bounds from the DS dimension](replicable-private-and-universal-learning/universal-multiclass-and-partial-learning/list-learning-and-multiclass-pseudo-cubes/ds-dimension-sample-complexity.md)
- Necessity of finite DS dimension for PAC learning (Daniely and Shalev-Shwartz (not read; unverified), as cited by Brukhim et al. in §1.1) and the class of Natarajan dimension one with infinite DS dimension (Theorem 2).

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran and A. Yehudayoff, [*A Characterization of Multiclass Learnability*](https://arxiv.org/abs/2203.01550v1), arXiv:2203.01550v1, §1.1, Theorems A and B and their reduction to Theorems 1 and 2 (pp. 3 to 4), §§4.5 and 5.4 (pp. 26 and 32). FOCS 2022 edition (not read; unverified).
