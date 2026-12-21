# Hilbert tensor identification for product measure spaces

Let $(X,\mu)$ and $(Y,\nu)$ be $\sigma$-finite measure spaces with separable complex $L^2$ spaces. Multiplication in independent variables gives a unitary map

$$L^2(X,\mu)\,\widehat\otimes\, L^2(Y,\nu)\ \longrightarrow\ L^2(X\times Y,\mu\times\nu),\qquad g\otimes h\longmapsto[(x,y)\mapsto g(x)h(y)].$$

Here $\widehat\otimes$ means completion for the Hilbert tensor inner product. The formula specifies the map on pure tensors and hence on their dense linear span; surjectivity concerns the completion, not just finite sums of products.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): applying the nonnegative product formula to $|g(x)|^2|h(y)|^2$ gives the product of squared norms. Applied to $|F(x,y)|^2$, it gives $\int_X\|F(x,\cdot)\|_2^2\,d\mu=\|F\|_2^2$, hence square-integrable sections for almost every $x$.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): the inner product of two separated products factors into the two $L^2$ inner products. This matches their tensor inner product; by linearity and completion the product map is an isometry with closed range. For $F$ orthogonal to all product basis vectors, integrate first in $y$.
- [Completed Tensor Product](../../hilbert-tensor-products/completed-tensor-product.md): the completed tensor basis is indexed by pairs. Its image consists of the functions $e_j(x)h_k(y)$; one still has to prove they span densely in the target.
- [A separable Hilbert space admits a countable Hilbert basis](../exists-countable-hilbert-basis.md): for each $k$, the coefficient $F_k(x)=\int_Y\overline{h_k(y)}F(x,y)\,d\nu(y)$ is orthogonal to every $e_j$, hence vanishes almost everywhere. Countability in $k$ gives one full-measure set of $x$ on which all coefficients vanish. Completeness in the second factor then gives $F(x,\cdot)=0$ there, proving surjectivity.
- [Cauchy–Schwarz inequality in an inner product space](../../inner-product-spaces-and-their-completions/cauchy-schwarz.md): on those sections, $|F_k(x)|\le\|h_k\|_2\|F(x,\cdot)\|_2$, giving $F_k\in L^2(X)$. The product of $F$ with the conjugate of $e_j(x)h_k(y)$ is integrable by Cauchy–Schwarz on the product space, as required for Fubini in (1.42)–(1.43).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=65), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.4, (1.39), p. 52, Lemma 1.10 and the product-measure example with (1.42)–(1.43), p. 53, here restricted to $\sigma$-finite measures and separable factors. For the nonnegative and integrable product formulas see Theorem A.27(i)–(ii), p. 320.
- Pinned Mathlib: [inner product of algebraic pure tensors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/TensorProduct.lean#L69-L71).
