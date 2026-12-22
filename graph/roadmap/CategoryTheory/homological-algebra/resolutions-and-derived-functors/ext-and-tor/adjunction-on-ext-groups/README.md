# Adjunction on Ext groups

For an adjunction $F:C\rightleftarrows D:G$ with $F$ left adjoint to $G$ between abelian categories with Ext, assume both functors are additive and preserve finite limits and colimits. For every $X$ in $C$, $Y$ in $D$ and natural number $n$, the adjunction induces an additive equivalence $\operatorname{Ext}^n(FX,Y)\cong\operatorname{Ext}^n(X,GY)$. The Ext groups of the two categories can be small in different universes.

## Idea

The forward map applies $G$ to the class, then pulls it back along the unit at $X$. The inverse uses $F$ and the counit at $Y$.

## Statements

- [Adjunction on Ext groups](statement.md) (`CategoryTheory.Adjunction.extEquiv`)
