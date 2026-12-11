# Pointwise superposition on real Lebesgue spaces

Let $\Omega\subseteq\mathbb R^n$ be bounded and Lebesgue measurable. For finite real exponents $p,q\ge1$ and a continuous scalar function $\varphi:\mathbb R\to\mathbb R$ for which $\varphi\circ u\in L^q(\Omega)$ whenever $u\in L^p(\Omega)$, the **superposition operator** (or Nemytskii operator) is the map $N_\varphi:L^p(\Omega)\to L^q(\Omega)$ defined by

$$ (N_\varphi u)(x)=\varphi(u(x)) \quad\text{for almost every }x\in\Omega. $$

Both spaces use real-valued functions modulo almost-everywhere equality.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=15), §13.3, Example 13.13, definition following (13.18), printed p. 392.
- [Composition by a zero-preserving Lipschitz map in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L763-L772), with equal exponents; [pointwise composition on continuous functions in ATLAS](https://github.com/facebookresearch/atlas-lean/blob/f9e34da2475ade7d9ce7af74a1d17aef8d9713a4/MathlibExt/Analysis/PDE/SemilinearFlow/Interface.lean#L617-L625), on a different space.
