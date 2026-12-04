# Braided monoidal categories

For an ordinary monoidal category $(\mathcal C,\otimes,\mathbf1)$, a braiding is a family of natural isomorphisms $\beta_{X,Y}:X\otimes Y\to Y\otimes X$. With associator $\alpha$, the two hexagon equations are

$$
\alpha_{Y,Z,X}\circ\beta_{X,Y\otimes Z}\circ\alpha_{X,Y,Z}
=(1_Y\otimes\beta_{X,Z})\circ\alpha_{Y,X,Z}\circ(\beta_{X,Y}\otimes1_Z)
$$


and

$$
\alpha^{-1}_{Z,X,Y}\circ\beta_{X\otimes Y,Z}\circ\alpha^{-1}_{X,Y,Z}
=(\beta_{X,Z}\otimes1_Y)\circ\alpha^{-1}_{X,Z,Y}\circ(1_X\otimes\beta_{Y,Z}).
$$


These equations and naturality are the full braiding datum.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [CategoryTheory.BraidedCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean), the named declaration and its defining fields or comparison construction.
