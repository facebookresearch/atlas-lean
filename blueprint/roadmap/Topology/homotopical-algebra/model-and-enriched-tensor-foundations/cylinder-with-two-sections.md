# Cylinders with two sections

In an ordinary category equipped with weak equivalences, a cylinder for an object $A$ consists of an object $I$, maps $i_0,i_1:A\to I$, and a weak equivalence $\pi:I\to A$ satisfying $\pi\circ i_0=1_A=\pi\circ i_1$. This native cylinder datum assumes neither a model structure nor a cofibration condition on its inclusions. A good cylinder additionally requires the map $A\amalg A\to I$ induced by the two sections to be a cofibration.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [HomotopicalAlgebra.Cylinder](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/ModelCategory/Cylinder.lean), the complete native structure and defining axioms.
