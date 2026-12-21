# Fullness of module-valued co-Yoneda on a full image

Let $C$ be an abelian category, $F:D\to C$ a full functor, and $G$ a projective separator of $C$. Suppose that for each object $X$ of $D$ there exists an epimorphism $G\to F(X)$. Then $X\mapsto\operatorname{Hom}_C(G,F(X))$ is a full functor to left modules over $\operatorname{End}(G)^{\mathrm{op}}$: every module map from its value at $X$ to its value at $Y$ is postcomposition by $F(f)$ for some $f:X\to Y$.

Source: Mathlib, [`CategoryTheory.Abelian.full_comp_preadditiveCoyonedaObj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Yoneda.lean#L64 "CategoryTheory.Abelian.full_comp_preadditiveCoyonedaObj").
