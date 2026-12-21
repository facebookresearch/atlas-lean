# The antipode square fixes primitive elements

Let $k$ be a commutative semiring and $H$ a Hopf algebra over $k$ whose underlying semiring is a ring. Denote the antipode, coproduct and counit by $S$, $\Delta$ and $\varepsilon$. For every $x\in H$ with $\varepsilon(x)=0$ and $\Delta(x)=1_H\otimes x+x\otimes 1_H$ in $H\otimes_k H$, one has $S(S(x))=x$.

## Sources

- Mathlib: [Bialgebra.IsPrimitiveElem.antipode_antipode](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/Primitive.lean#L44 "Bialgebra.IsPrimitiveElem.antipode_antipode").
- D. Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://arxiv.org/pdf/2109.02101v3), *Communications in Mathematics* **31** (2023), no. 1, Lemma 2.12(d), p. 311, for a commutative base ring.
