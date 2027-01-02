# Hilbert tensor identification for product measure spaces

Let $(X,\mu)$ and $(Y,\nu)$ be $\sigma$-finite measure spaces with separable complex $L^2$ spaces. Multiplication in independent variables gives a unitary map

$$L^2(X,\mu)\,\widehat\otimes\, L^2(Y,\nu)\ \longrightarrow\ L^2(X\times Y,\mu\times\nu),\qquad g\otimes h\longmapsto[(x,y)\mapsto g(x)h(y)].$$

Here $\widehat\otimes$ means completion for the Hilbert tensor inner product. The formula specifies the map on pure tensors and hence on their dense linear span; surjectivity concerns the completion, not just finite sums of products.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=65), 2nd ed., AMS Graduate Studies in Mathematics 157, §1.4, (1.39), p. 52, Lemma 1.10 and the product-measure example with (1.42)–(1.43), p. 53, here restricted to $\sigma$-finite measures and separable factors. For the nonnegative and integrable product formulas see Theorem A.27(i)–(ii), p. 320.
- Pinned Mathlib: [inner product of algebraic pure tensors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/TensorProduct.lean#L69-L71).
