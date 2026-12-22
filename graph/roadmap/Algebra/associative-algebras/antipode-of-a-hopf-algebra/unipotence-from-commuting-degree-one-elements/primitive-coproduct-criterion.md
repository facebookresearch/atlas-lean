# Coproduct criterion for primitive elements

Let $H$ be a bialgebra over a commutative semiring $k$. Assume that addition in $H$ is cancellative. Write $1_H$ for the unit, $\Delta$ for the coproduct and $\varepsilon$ for the counit. For $x\in H$, being primitive (having $\varepsilon(x)=0$ and the coproduct below) is equivalent to the single condition

$$
\Delta(x)=1_H\otimes x+x\otimes 1_H
\quad\text{in } H\otimes_k H.
$$

## Sources

- Mathlib: [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Bialgebra/Primitive.lean#L58 "Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul").
- D. Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://arxiv.org/pdf/2109.02101v3), *Communications in Mathematics* **31** (2023), no. 1, Definition 2.11, p. 311, for the coproduct convention over a ring.
