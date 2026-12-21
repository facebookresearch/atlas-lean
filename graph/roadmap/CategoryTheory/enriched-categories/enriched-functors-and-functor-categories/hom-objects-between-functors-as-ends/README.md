# Hom-objects between functors as ends

Let $J$ be a category and let the ordinary category $C$ be compatibly enriched over a monoidal category $V$. Write $H(X,Y)$ for the hom-object in $V$ from $X$ to $Y$. For functors $F,G:J\to C$, form the bifunctor on $J^{\mathrm{op}}\times J$ given by $(i,j)\mapsto H(F(i),G(j))$. If its end exists, that end is the enriched hom-object from $F$ to $G$: it is universal among objects with a family of maps to the diagonal terms compatible with all arrows of $J$.

## Idea

Its projections give one component for each index. The end condition imposes compatibility with every arrow of $J$, the enriched counterpart of naturality.

## Statements

- [Hom-objects between functors as ends: definition](statement.md) (`CategoryTheory.Enriched.FunctorCategory.enrichedHom`)
