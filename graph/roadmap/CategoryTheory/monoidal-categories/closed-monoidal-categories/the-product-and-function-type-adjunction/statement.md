# The product and function-type adjunction

For a type $X$, working with types in its universe, the functor $X\times-$ is left adjoint to the function-type functor $Y\mapsto(X\to Y)$. At a type $Z$ the unit sends $z\in Z$ to the function $x\mapsto(x,z)$; at a type $Y$ the counit sends a pair $(x,f)$ with $x\in X$ and $f:X\to Y$ to $f(x)$.

Source: Mathlib, [`CategoryTheory.Types.tensorProductAdjunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Types.lean#L37 "CategoryTheory.Types.tensorProductAdjunction").
