# Cartesian tensor products

In a cartesian monoidal category the tensor unit $I$ is terminal. Write $!_Z:Z\to I$ for the unique arrow. For each $X,Y$, the tensor $X\otimes Y$ is a binary product with projections $\rho_X\circ(1_X\otimes !_Y)$ and $\lambda_Y\circ(!_X\otimes 1_Y)$, where $\rho$ and $\lambda$ are the right and left unitors. Thus each projection discards the other factor before removing the unit.

Source: Mathlib, [`CategoryTheory.CartesianMonoidalCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L97 "CategoryTheory.CartesianMonoidalCategory").
