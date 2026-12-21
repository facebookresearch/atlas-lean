# Testing equivalence of path chains on their traces

Let $\Gamma_1$ and $\Gamma_2$ be two chains in $U\subseteq\mathbb C$. Each is a finite integer combination of continuous paths on compact intervals, with a finite partition of each interval into $C^1$ pieces whose velocities are nonzero up to the endpoints (one-sided there). Write $K$ for the union of the images of all paths in these presentations. For a continuous complex-valued function on $K$, its integral on a chain is the signed sum of the path integrals, using the integer coefficients of the chain.

The following three tests for equivalence of the chains agree: the integrals on $\Gamma_1$ and $\Gamma_2$ are equal for every continuous complex-valued function on $U$; they are equal for every such function on $\mathbb C$; and they are equal for every such function on $K$ with its subspace topology. The last test uses one function on the union of the two traces, not a separate choice for each path.

## Depends on

- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): each summand has a continuous parametrization on a compact real interval.
- [Partition of an interval](../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md): regularity and integration are taken separately on the finitely many pieces.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the derivative on each closed parameter piece extends continuously to its endpoints.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the test functions are continuous, without a holomorphy hypothesis.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): on each smooth piece use the parameter integral of $f(\gamma(t))\gamma^{\prime}(t)$, so only values on the image of that path occur.

## Proof depends on

- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md): each path image is compact, being the continuous image of a compact interval; a finite union of these images is compact.
- [A compact subset of a Hausdorff space is closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md): the resulting union is closed in the complex plane.
- [Tietze extension theorem for functions into a closed interval](../../../../Topology/general-topology/tietze-extension.md): the real and imaginary parts of any continuous test on the compact trace are bounded. Extend each from that closed set to the plane by the real interval-valued extension theorem, then recombine them. Conversely, tests on the plane restrict to $U$ and tests on $U$ restrict to $K$ without changing either integral.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=59), v1.10 (November 5, 2026), §3.1, Definition 3.1.9, p. 58, and Remark 3.1.10, p. 59, for the equivalence tests; Definitions 3.1.1 and 3.1.3, pp. 52–53, for the path convention and the integral.
- Pinned Mathlib: [the closed-set extension theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/TietzeExtension.lean#L65-L72) and [its complex-valued instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Tietze.lean#L37-L38).
