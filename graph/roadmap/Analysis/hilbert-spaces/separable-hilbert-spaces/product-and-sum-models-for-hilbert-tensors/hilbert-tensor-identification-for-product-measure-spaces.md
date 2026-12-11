# Hilbert tensor identification for product measure spaces

Let $(X,\mu)$ and $(Y,\nu)$ be $\sigma$-finite measure spaces with separable complex $L^2$ spaces. Multiplication in independent variables gives a unitary map

$$L^2(X,\mu)\,\widehat\otimes\, L^2(Y,\nu)\ \longrightarrow\ L^2(X\times Y,\mu\times\nu),\qquad g\otimes h\longmapsto[(x,y)\mapsto g(x)h(y)].$$

Here $\widehat\otimes$ means completion for the Hilbert tensor inner product. The formula specifies the map on pure tensors and hence on their dense linear span; surjectivity concerns the completion, not just finite sums of products.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): the inner product of two separated products factors into the two $L^2$ inner products. This matches their tensor inner product; by linearity and completion the product map is an isometry with closed range. For $F$ orthogonal to all product basis vectors, integrate first in $y$.
- [Completed Tensor Product](../../hilbert-tensor-products/completed-tensor-product.md): the completed tensor basis is indexed by pairs. Its image consists of the functions $e_j(x)h_k(y)$; one still has to prove they span densely in the target.
- [A separable Hilbert space admits a countable Hilbert basis](../exists-countable-hilbert-basis.md): for each $k$, the coefficient $F_k(x)=\int_Y\overline{h_k(y)}F(x,y)\,d\nu(y)$ is orthogonal to every $e_j$, hence vanishes almost everywhere. Countability in $k$ gives one full-measure set of $x$ on which all coefficients vanish. Completeness in the second factor then gives $F(x,\cdot)=0$ there, proving surjectivity.
- [Cauchy–Schwarz inequality in an inner product space](../../inner-product-spaces-and-their-completions/cauchy-schwarz.md): almost every section $F(x,\cdot)$ lies in $L^2(Y)$ and $|F_k(x)|\le\|h_k\|_2\|F(x,\cdot)\|_2$, so the section coefficient lies in $L^2(X)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=65), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.4, (1.39), p. 52, Lemma 1.10 and the product-measure example with (1.42)–(1.43), p. 53, here restricted to $\sigma$-finite measures and separable factors.
- Pinned Mathlib: [inner product of algebraic pure tensors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/TensorProduct.lean#L69-L71).
