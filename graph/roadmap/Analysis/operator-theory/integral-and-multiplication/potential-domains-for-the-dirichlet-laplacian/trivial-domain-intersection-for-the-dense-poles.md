# Trivial operator-domain intersection for the dense-pole potential

Let $A$ be the Dirichlet Laplacian on $L^2(0,1)$ and $q$ the $L^1$ potential obtained from the rational poles $2^{-j}|x-r_j|^{-1/2}$. Its maximal multiplication operator $M_q$ is self-adjoint, but

$$D(A)\cap D(M_q)=\{0\}.$$

## Depends on

- [Dirichlet operator and potential domains on the unit interval](dirichlet-operator-and-potential-domains.md)
- [Potential with inverse-square-root poles at rational points](potential-with-inverse-square-root-poles.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): the nonnegative partial sums increase to a representative of the stated $L^1$ limit, which dominates every individual pole almost everywhere.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): a nonzero value at a pole gives a positive lower bound for the modulus in a neighborhood of that pole; agreement with zero on the dense rationals then gives agreement everywhere.
- [Self-adjointness of maximal real multiplication operators](self-adjointness-of-maximal-real-multiplication-operators.md): the level-set cutoff argument applies to the real potential $q$.
- [Vanishing at a pole of the dense-pole potential](vanishing-at-a-pole-of-the-dense-pole-potential.md): a continuous representative whose product with $q$ is square-integrable vanishes at each rational pole.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=186), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.5, opening example, p. 174, paragraph containing the series and the argument at each rational point; §2.2, (2.22)–(2.27) and the conclusion for real multipliers, pp. 68–69.
- Pinned Mathlib proof inputs: [intervalIntegral.integrableOn_Ioo_rpow_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrability/Basic.lean#L75-L76) excludes exponent $-1$ on the right of a pole after translation. [Rat.denseRange_cast](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/Archimedean.lean#L32-L35) gives rational density, restricted here to the open interval; [Continuous.ext_on](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Hausdorff.lean#L517-L519) extends equality of continuous functions from its dense subset. None states the operator-domain theorem.
