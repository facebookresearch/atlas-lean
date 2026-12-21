# Hopf algebra over a commutative semiring

Let $k$ be a commutative semiring and $H$ a semiring. A Hopf algebra structure on $H$ over $k$ consists of a $k$-bialgebra structure and a $k$-linear map $S:H\to H$, called the antipode, satisfying

$$
m\circ(S\otimes\mathrm{id}_H)\circ\Delta
=\eta\circ\varepsilon
=m\circ(\mathrm{id}_H\otimes S)\circ\Delta.
$$

Here $m:H\otimes_k H\to H$ is multiplication, $\eta:k\to H$ the unit map, $\Delta:H\to H\otimes_k H$ the coproduct and $\varepsilon:H\to k$ the counit. Tensor products of maps are over $k$.

## Sources

- Mathlib: [HopfAlgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/Basic.lean#L63 "HopfAlgebra").
- D. Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://arxiv.org/pdf/2109.02101v3), *Communications in Mathematics* **31** (2023), no. 1, Remark 3.3, p. 325, (57) and (58), for the ring case.
