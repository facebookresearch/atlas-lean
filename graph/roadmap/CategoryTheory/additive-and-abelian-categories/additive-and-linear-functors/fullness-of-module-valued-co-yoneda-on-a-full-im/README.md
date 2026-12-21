# Fullness of module-valued co-Yoneda on a full image

Let $C$ be an abelian category, $F:D\to C$ a full functor, and $G$ a projective separator of $C$. Suppose that for each object $X$ of $D$ there exists an epimorphism $G\to F(X)$. Then $X\mapsto\operatorname{Hom}_C(G,F(X))$ is a full functor to left modules over $\operatorname{End}(G)^{\mathrm{op}}$: every module map from its value at $X$ to its value at $Y$ is postcomposition by $F(f)$ for some $f:X\to Y$.

## Idea

Precomposition by endomorphisms of $G$ makes each hom group a right module. The conclusion concerns maps respecting this action, not arbitrary homomorphisms of the underlying groups.

## Statements

- [Fullness of module-valued co-Yoneda on a full image](statement.md) — `CategoryTheory.Abelian.full_comp_preadditiveCoyonedaObj`.
