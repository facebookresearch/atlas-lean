# Exact functors preserve Yoneda products

Let $T \colon C \to D$ be an additive functor between abelian categories, preserving finite
limits and finite colimits. Assume both categories admit Ext groups, small in possibly different
universes. Write $T_*$ for transport of Ext classes by $T$.

For objects $X,Y,Z$ of $C$, nonnegative integers $p,q$ and classes
$\alpha \in \operatorname{Ext}^p_C(X,Y)$ and $\beta \in \operatorname{Ext}^q_C(Y,Z)$, write
$\beta \circ \alpha$ for their Yoneda product, with $\alpha$ first. Then

$$T_*(\beta \circ \alpha) = T_*(\beta) \circ T_*(\alpha)
  \quad\text{in }\operatorname{Ext}^{p+q}_D(TX,TZ).$$

## Sources

- Mathlib, `CategoryTheory.Abelian.Ext.mapExactFunctor_comp` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Homology/DerivedCategory/Ext/Map.lean:219`).
