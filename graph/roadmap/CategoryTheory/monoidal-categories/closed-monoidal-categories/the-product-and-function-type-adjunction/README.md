# The product and function-type adjunction

For a type $X$, working with types in its universe, the functor $X\times-$ is left adjoint to the function-type functor $Y\mapsto(X\to Y)$. At a type $Z$ the unit sends $z\in Z$ to the function $x\mapsto(x,z)$; at a type $Y$ the counit sends a pair $(x,f)$ with $x\in X$ and $f:X\to Y$ to $f(x)$.

## Idea

This adjunction converts a function on pairs into a family of functions. The second argument is the parameter of the family in this ordering of the product.

## Statements

- [The product and function-type adjunction](statement.md) (`CategoryTheory.Types.tensorProductAdjunction`)
