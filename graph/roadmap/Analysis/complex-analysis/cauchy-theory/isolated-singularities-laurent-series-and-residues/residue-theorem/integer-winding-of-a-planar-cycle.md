# The winding number of a planar cycle is an integer

Let $\Gamma=\sum_{j\in J}m_j\gamma_j$ be a cycle in the complex plane. Here $J$ is finite, $m_j\in\mathbb Z$, and each $\gamma_j$ is a closed piecewise $C^1$ path on a compact interval. On each piece its velocity is nonzero, including the one-sided velocities at the endpoints. Let $a\in\mathbb C$ lie off the traces of all the paths.

The integrality assertion attributed to Jiří Lebl, Proposition 4.1.2, pp. 94–95 (not read; unverified), is that the signed winding number satisfies

$$
n(\Gamma;a)=\frac{1}{2\pi i}\sum_{j\in J}m_j\int_{\gamma_j}\frac{dz}{z-a}\in\mathbb Z.
$$

The empty family has winding number zero.

## Depends on

- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Path in a topological space](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Cauchy-type integral of a continuous density](../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): the density is one.
- [Winding number and null homology for a planar cycle](../argument-principle/weights-and-signed-winding/null-homologous-plane-cycle.md): the signed integral and index conventions. No null-homology assumption is needed.

## Proof depends on

- [Multiplying a finite sum by a constant](../../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): the normalization factor is $(2\pi i)^{-1}$.
- Integrality for one closed path (`Complex.exists_windingNumber_eq_intCast`) and preservation of finite sums and products by the inclusion of the integers into the complex numbers (`Int.cast_sum`, `Int.cast_mul`).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=94), v1.10 (November 5, 2026), §4.1, Definition 4.1.1 and Proposition 4.1.2, pp. 94–95; Definitions 3.1.1 (p. 52) and 3.2.5 (p. 61) (not read; unverified).
- ATLAS, [integrality for a single closed piecewise $C^1$ path](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/library/MathlibExt/Analysis/Complex/WindingNumber.lean#L407-L414), even with vanishing velocities.
- Mathlib, [integer casts of sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Ring/Finset.lean#L384-L386) and [integer casts of products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Int/Defs.lean#L58-L65).
