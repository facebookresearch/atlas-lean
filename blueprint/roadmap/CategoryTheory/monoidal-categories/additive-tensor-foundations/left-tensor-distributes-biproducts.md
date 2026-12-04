# Left tensor distributes over finite biproducts

Let $\mathcal C$ be an ordinary preadditive monoidal category whose tensor whiskering preserves sums and zero morphisms, and suppose that $\mathcal C$ has finite biproducts. For any finite type $J$, object $X$, and family $(Y_j)_{j\in J}$, there is a canonical isomorphism

$$
X\otimes\bigoplus_{j\in J}Y_j\ \cong\ \bigoplus_{j\in J}(X\otimes Y_j).
$$


It is the biproduct comparison of the additive functor $X\otimes-$. No braiding or closed-monoidal hypothesis is required.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.leftDistributor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Preadditive.lean), the named declaration and its defining fields or comparison construction.
