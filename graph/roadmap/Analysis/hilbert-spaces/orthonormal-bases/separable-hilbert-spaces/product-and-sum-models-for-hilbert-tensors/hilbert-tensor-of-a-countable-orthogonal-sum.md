# Hilbert tensor of a countable orthogonal sum

Let $K$ and $H_j$ ($j\ge1$) be separable complex Hilbert spaces. Write $\bigoplus_j H_j$ for the Hilbert sum: elements are families $x=(x_j)$ with $\sum_j\|x_j\|^2<\infty$, with the sum of the coordinate inner products. The canonical unitary identification

$$\left(\bigoplus_j H_j\right)\widehat\otimes K\ \longrightarrow\ \bigoplus_j\bigl(H_j\widehat\otimes K\bigr)$$

sends $x\otimes y$ to $(x_j\otimes y)_j$. All tensor products are completed in their Hilbert norm. The pure-tensor formula is not an assertion that an arbitrary family of component tensors is itself a single pure tensor.

## Depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-direct-sum-finite.md): the linked finite inner product describes each finite coordinate truncation; the full sum uses square-summable families.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Completed Tensor Product](../../../hilbert-tensor-products/completed-tensor-product.md): independent verification of Problem 1.13: choose Hilbert bases in each $H_j$ and in $K$. Placing the component bases in their respective coordinates gives a Hilbert basis of the sum, by finite-coordinate approximation. The tensor basis in the source and the single-coordinate tensor bases in the target have the same index triples. Matching them preserves inner products on their finite spans, so it extends to a linear isometry on the completion.
- [Dense factor spans generate a dense completed tensor span](../../../hilbert-tensor-products/dense-span-completed-tmul.md): the target basis spans densely: first truncate the coordinates, then approximate in each of the finitely many components by finite linear combinations of basis tensors. Thus the isometry is onto. For arbitrary $x=(x_j)$ and $y$, approximate by finite basis expansions; continuity of the pure tensor map and $\sum_j\|x_j\otimes y\|^2=\|y\|^2\sum_j\|x_j\|^2$ give the stated coordinate formula.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=65), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.4, Hilbert sum and tensor inner product, (1.35)–(1.39), pp. 52–53; the unitary identification is stated in (1.44)–(1.45), pp. 53–54. Its proof is assigned as Problem 1.13, p. 54.
- Pinned Mathlib: [inner product of algebraic pure tensors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/TensorProduct.lean#L69-L71). The [sum inner product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L150-L156) and [convergence of finite coordinate sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L1169-L1174) are separate inputs, not a formalization of the tensor identification.
