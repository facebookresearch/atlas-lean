# Hilbert tensor of a countable orthogonal sum

Let $K$ and $H_j$ ($j\ge1$) be separable complex Hilbert spaces. Write $\bigoplus_j H_j$ for the Hilbert sum: elements are families $x=(x_j)$ with $\sum_j\|x_j\|^2<\infty$, with the sum of the coordinate inner products. The canonical unitary identification

$$\left(\bigoplus_j H_j\right)\widehat\otimes K\ \longrightarrow\ \bigoplus_j\bigl(H_j\widehat\otimes K\bigr)$$

sends $x\otimes y$ to $(x_j\otimes y)_j$. All tensor products are completed in their Hilbert norm. The pure-tensor formula is not an assertion that an arbitrary family of component tensors is itself a single pure tensor.

## Depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-direct-sum-finite.md): the linked finite inner product describes each finite coordinate truncation; the full sum uses square-summable families.

## Proof depends on

- [Completed Tensor Product](../../hilbert-tensor-products/completed-tensor-product.md): independent verification: choose bases in the $H_j$ and in $K$. The union of the single-coordinate bases is an orthonormal basis of the sum, since coordinate truncations converge. The displayed map takes each resulting tensor basis vector to the corresponding basis tensor supported in one coordinate of the target.
- [Dense factor spans generate a dense completed tensor span](../../hilbert-tensor-products/dense-span-completed-tmul.md): finite sums of pure tensors are dense in each component. Finite-coordinate vectors are dense in the Hilbert sum of components, so the image of the isometry is dense and closed. Truncating $x$ recovers the pure-tensor formula for an arbitrary square-summable family.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=65), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.4, Hilbert sum and tensor inner product, (1.35)–(1.39), pp. 52–53; the unitary identification is stated in (1.44)–(1.45), pp. 53–54. Its proof is assigned as Problem 1.13, p. 54.
- Pinned Mathlib: [inner product of algebraic pure tensors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/TensorProduct.lean#L69-L71). The [sum inner product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L150-L156) and [convergence of finite coordinate sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L1169-L1174) are separate inputs, not a formalization of the tensor identification.
