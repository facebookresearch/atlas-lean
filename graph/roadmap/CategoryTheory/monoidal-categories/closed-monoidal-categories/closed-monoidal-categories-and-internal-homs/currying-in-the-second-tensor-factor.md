# Naturality of currying in the second tensor factor

Let $A$ be an object of a monoidal category $\mathcal C$ with a chosen adjunction $A\otimes-\dashv[A,-]$. Write $\widehat g:X\to[A,Y]$ for the transpose of $g:A\otimes X\to Y$.

For objects $X',X,Y$ and morphisms $x:X'\to X$ and $g:A\otimes X\to Y$,

$$
\widehat{g\circ(1_A\otimes x)}=\widehat g\circ x.
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CategoryTheory.MonoidalClosed.curry_natural_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L161 "CategoryTheory.MonoidalClosed.curry_natural_left").
