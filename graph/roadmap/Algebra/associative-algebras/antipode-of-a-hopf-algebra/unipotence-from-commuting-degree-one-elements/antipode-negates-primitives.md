# The antipode negates primitive elements

Let $H$ be a Hopf algebra over a commutative semiring $k$, with $H$ a ring. Write $S$ for its antipode, $\Delta$ for its coproduct and $\varepsilon$ for its counit. If $x\in H$ is primitive, meaning that $\varepsilon(x)=0$ and $\Delta(x)=1_H\otimes x+x\otimes 1_H$ in $H\otimes_k H$, then $S(x)=-x$.

## Sources

- Mathlib: [Bialgebra.IsPrimitiveElem.antipode_eq_neg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/Primitive.lean#L36 "Bialgebra.IsPrimitiveElem.antipode_eq_neg").
- D. Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://arxiv.org/pdf/2109.02101v3), *Communications in Mathematics* **31** (2023), no. 1, Lemma 2.12(c), p. 311, for a commutative base ring.
