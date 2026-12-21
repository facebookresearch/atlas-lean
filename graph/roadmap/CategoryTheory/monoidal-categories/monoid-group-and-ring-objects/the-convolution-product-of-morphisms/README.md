# The convolution product of morphisms

In a monoidal category, fix a comonoid $M$ with comultiplication $\Delta_M$ and a monoid $N$ with multiplication $\mu_N$. Mathlib equips a copy of $\operatorname{Hom}(M,N)$, called `Conv M N`, with convolution. For $f,g$ in this copy the underlying arrow of their convolution product is $\mu_N\circ(f\otimes g)\circ\Delta_M$.

## Idea

The comultiplication $\Delta_M$ supplies the two inputs needed by $f$ and $g$; the multiplication $\mu_N$ combines their outputs. Neither the source nor the target needs both structures.

## Statements

- [The convolution product of morphisms](statement.md) (`CategoryTheory.Conv.mul_eq`)
