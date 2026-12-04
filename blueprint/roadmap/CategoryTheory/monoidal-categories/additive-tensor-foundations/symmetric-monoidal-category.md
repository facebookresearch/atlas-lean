# Symmetric monoidal categories

A symmetric structure on an ordinary monoidal category is a braiding $\beta$, natural in both variables and satisfying both hexagon equations, with the additional symmetry equation

$$
\beta_{Y,X}\circ\beta_{X,Y}=1_{X\otimes Y}
$$


for every pair of objects $X,Y$. In particular, the reverse braiding is the inverse of the original one.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.SymmetricCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean), the named declaration and its defining fields or comparison construction.
