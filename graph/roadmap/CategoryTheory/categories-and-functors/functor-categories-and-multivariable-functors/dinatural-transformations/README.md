# Dinatural transformations

For bifunctors $F,G:C^{\mathrm{op}}\times C\to D$, a dinatural transformation has components $a_X:F(X,X)\to G(X,X)$. For each arrow $f:X\to Y$, the two maps from $F(Y,X)$ to $G(X,Y)$ must coincide: $G(1,f)\circ a_X\circ F(f,1)=G(f,1)\circ a_Y\circ F(1,f)$.

## Idea

Components only exist on the diagonal. The comparison must therefore start at a mixed pair and reach the diagonal by two different routes.

## Statements

- [Dinatural transformations: definition](statement.md) (`CategoryTheory.DinatTrans`)
