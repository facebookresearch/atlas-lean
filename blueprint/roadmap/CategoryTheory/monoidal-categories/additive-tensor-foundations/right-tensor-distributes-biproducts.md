# Right tensor distributes over finite biproducts

Let $\mathcal C$ be an ordinary preadditive monoidal category whose tensor whiskering preserves sums and zero morphisms, and suppose that $\mathcal C$ has finite biproducts. For any finite type $J$, family $(Y_j)_{j\in J}$, and object $X$, there is a canonical isomorphism

$$
\left(\bigoplus_{j\in J}Y_j\right)\otimes X\ \cong\ \bigoplus_{j\in J}(Y_j\otimes X).
$$


It is the biproduct comparison of the additive functor $-\otimes X$. No braiding or closed-monoidal hypothesis is required.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.rightDistributor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Preadditive.lean), the named declaration and its defining fields or comparison construction.
