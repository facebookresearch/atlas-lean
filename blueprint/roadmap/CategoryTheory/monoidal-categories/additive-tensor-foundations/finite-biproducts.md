# Categories with finite biproducts

Let $\mathcal C$ be an ordinary category with zero morphisms. It has finite biproducts when every finite family $(X_j)_{j\in J}$ has an object $B$ with projections $\pi_j:B\to X_j$ and injections $\iota_j:X_j\to B$ satisfying

$$
\pi_{j'}\circ\iota_j=
\begin{cases}1_{X_j},&j=j',\\0,&j\ne j',\end{cases}
$$


such that the projections form a product cone and the injections form a coproduct cocone. The native condition quantifies over $J=\operatorname{Fin}(n)$ for every $n\ge0$; transport along finite-set equivalences gives the condition for arbitrary finite $J$. The empty biproduct is a zero object. Preadditive morphism groups are a further structure.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Limits.HasFiniteBiproducts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Biproducts.lean), the named declaration and its defining fields or comparison construction.
