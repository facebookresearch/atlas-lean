# Sheafified left Kan extension is left adjoint to restriction

Let $u \colon C \to D$ be a continuous functor of sites with topologies $J$ on $C$ and $K$ on
$D$, and let $A$ be a category. Suppose every presheaf $C^{\mathrm{op}} \to A$ has a left Kan
extension along $u^{\mathrm{op}}$, and the inclusion of $A$-valued $K$-sheaves into presheaves
has a left adjoint $a_K$.

The functor sending a $J$-sheaf $F$ to the sheafification of the left Kan extension of its
underlying presheaf is left adjoint to restriction. In other words, for $A$-valued sheaves $F$
on $C$ and $G$ on $D$ there is a bijection, natural in both variables,

$$\operatorname{Hom}_{K}(a_K\operatorname{Lan}_{u^{\mathrm{op}}} F,G)
  \cong \operatorname{Hom}_{J}(F,G\circ u^{\mathrm{op}}).$$

## Sources

- Mathlib, `CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/CategoryTheory/Sites/Pullback.lean:75`).
