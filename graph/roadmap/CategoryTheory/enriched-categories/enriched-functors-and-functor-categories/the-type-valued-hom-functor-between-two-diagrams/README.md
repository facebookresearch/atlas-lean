# The type-valued hom functor between two diagrams

Let $F,G:C\to D$ be functors. Their type-valued hom functor on $C$ assigns to $X$ the families of arrows $a_{Y,f}:F(Y)\to G(Y)$ for all $Y$ and $f:X\to Y$ such that $G(g)\circ a_{Y,f}=a_{Z,g\circ f}\circ F(g)$ for each $g:Y\to Z$. An arrow $h:X\to X'$ sends a family to the family indexed by $f':X'\to Y$ with entries $a_{Y,f'\circ h}$. If the objects and homs of $C$ have universes $u,v$ and the homs of $D$ have universe $t$, the values have universe $\max(u,v,t)$.

## Idea

Unlike a single natural transformation, a family at $X$ can depend on the chosen map out of $X$. Ignoring that index recovers the familiar naturality equation.

## Statements

- [The type-valued hom functor between two diagrams](statement.md) (`CategoryTheory.Functor.functorHom`)
