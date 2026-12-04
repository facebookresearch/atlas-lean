# The totality criterion for finite biproducts

Let $\mathcal C$ be an ordinary preadditive category and let $J$ be a finite type with a chosen enumeration. For a family $(X_j)_{j\in J}$, suppose a bicone has point $B$, projections $\pi_j$, and injections $\iota_j$ with $\pi_{j'}\circ\iota_j=\delta_{j,j'}$. If

$$
\sum_{j\in J}\iota_j\circ\pi_j=1_B,
$$

then its projections form a product cone and its injections form a coproduct cocone. The product lift of maps $f_j:T\to X_j$ is $\sum_j\iota_j\circ f_j$, and the coproduct descent of maps $g_j:X_j\to T$ is $\sum_jg_j\circ\pi_j$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Limits.isBilimitOfTotal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Biproducts.lean), the named construction and its proof.
