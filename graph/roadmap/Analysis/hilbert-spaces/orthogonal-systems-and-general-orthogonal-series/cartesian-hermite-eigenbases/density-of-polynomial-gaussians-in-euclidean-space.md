# Density of polynomial multiples of a Gaussian in Euclidean space

For a positive integer $d$, consider the complex linear span in $L^2(\mathbb R^d,dx)$ of the functions

$$
x\longmapsto x^\alpha e^{-|x|^2/2},\qquad \alpha\in\{0,1,2,\ldots\}^d,
$$

where $x^\alpha=\prod_{j=1}^d x_j^{\alpha_j}$ and $|x|$ is the Euclidean norm. This span is dense: every complex square-integrable function is a norm limit of finite linear combinations of these functions.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Multi-index monomial](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Vanishing of all Gaussian-weighted moments](vanishing-of-all-gaussian-weighted-moments.md)
- [A complete subspace has an orthogonal projection](../../of-complete-space.md)
- [Dense factor spans generate a dense completed tensor span](../../hilbert-tensor-products/dense-span-completed-tmul.md)
- [Completed Tensor Product](../../hilbert-tensor-products/completed-tensor-product.md)

## Expansion

- Prove that for every integer $d\ge2$ the map sending $\varphi\otimes\tilde\varphi$ to the function $(x,y)\mapsto\varphi(x)\tilde\varphi(y)$ extends to a unitary map from the [completed tensor product](../../hilbert-tensor-products/completed-tensor-product.md) $L^2(\mathbb R^{d-1},dx)\otimes L^2(\mathbb R,dx)$ onto $L^2(\mathbb R^d,dx)$ (Teschl, 2014, §1.4, the example after Lemma 1.10, (1.42)–(1.43), p. 53).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=222), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.2, pp. 210–211, (8.22) and Lemma 8.3; §1.4, p. 53, Lemma 1.10 and the product-measure example (1.42)–(1.43).
