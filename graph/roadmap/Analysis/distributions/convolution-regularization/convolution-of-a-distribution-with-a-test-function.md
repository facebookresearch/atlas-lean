# Convolution of a distribution with a compactly supported test function

Let $T$ be a distribution on $\mathbb R^n$, that is, a continuous complex-linear functional on $C_c^\infty(\mathbb R^n;\mathbb C)$. For a test function $k$ in that space, define $T*k:\mathbb R^n\to\mathbb C$ by evaluating $T$ on a different test at each point:

$$
(T*k)(x)=\langle T,\,y\mapsto k(x-y)\rangle.
$$

## Depends on

- [Complex Distribution](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/tempered-distributions-and-tempered-holomorphic/tempered-distribution-section-models/complex-distribution.md)
- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Variable-order neighbourhoods in the space of test functions](../spaces-of-test-functions/variable-order-test-function-neighbourhoods.md): the topology on the complex-valued test functions.
- [Affine precomposition of a test function](../test-function-pullbacks/affine-precomp.md)

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=67), 1 December 2026, §6.1, Definition 6.1, (6.2), p. 67 (the compactly supported kernel case); §2.1, Definition 2.1, p. 27, and (2.4), p. 28.
