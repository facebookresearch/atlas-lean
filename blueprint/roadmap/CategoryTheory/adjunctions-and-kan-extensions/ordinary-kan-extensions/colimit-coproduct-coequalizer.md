# A diagram colimit from coproducts and a coequalizer

Let $F:J\to\mathcal C$ be a functor of ordinary categories. Assume the existence of the coproduct $\coprod_{j\in J}F(j)$, the coproduct $\coprod_{f:j\to k}F(j)$ over all arrows of $J$, and all coequalizers in $\mathcal C$. A colimit cocone for $F$ is obtained by coequalizing the two maps

$$
\coprod_{f:j\to k}F(j)\rightrightarrows\coprod_{j\in J}F(j),
$$

whose components are respectively the inclusion into the $j$ summand and the composite of $F(f)$ with the inclusion into the $k$ summand. The colimit legs are the summand inclusions followed by the coequalizer projection. The hypotheses require the two indicated coproducts; the native constructor assumes all coequalizers.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.Limits.colimitCoconeOfCoequalizerAndCoproduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Constructions/LimitsOfProductsAndEqualizers.lean), the named construction and its proof.
