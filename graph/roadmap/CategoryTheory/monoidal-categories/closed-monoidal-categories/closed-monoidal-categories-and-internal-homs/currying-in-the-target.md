# Naturality of currying in the target

Let $A$ be an object of a monoidal category $\mathcal C$ with a chosen adjunction $A\otimes-\dashv[A,-]$. Write $\widehat g:X\to[A,Y]$ for the transpose of $g:A\otimes X\to Y$.

For objects $X,Y,Y'$ and morphisms $g:A\otimes X\to Y$ and $y:Y\to Y'$, let $[A,y]$ be the image of $y$ under the right adjoint. Then

$$
\widehat{y\circ g}=[A,y]\circ\widehat g.
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CategoryTheory.MonoidalClosed.curry_natural_right](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L165 "CategoryTheory.MonoidalClosed.curry_natural_right").
