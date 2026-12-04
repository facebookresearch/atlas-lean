# Szankowski’s bounded Hilbert-operator approximation counterexample

This bounded source slice develops the published complex B(H) counterexample, its explicit real-scalar comparison, and the norm-one separable corner reduction for arbitrary infinite-dimensional Hilbert spaces. Its 50 articles include the supporting cofinite ultrafilter and compactness criterion. The separate separable C-star corollaries, other Banach counterexamples, and the rest of issue #4301 remain outside this slice.

## Primary source

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [published source](https://doi.org/10.1007/BF02392870). The full proof in Sections 1–5 is used.

## Construction and normalization

The matrix norms use Euclidean complex coordinate spaces and finite projective presentations. The prefix Hilbert basis is \(\sqrt{|D_n|}1_a\), and the finite trace functional has factor \(1/|D_m|\). The finite fields supply index sets; the operators have real sign matrices acting on complex Hilbert spaces.

The next-coordinate labels lie in \(K_{n+1}\), and the full \(U_{s,t}\) matrix domain is \(D_t\). Raw Hadamard row and column sums are \(\sqrt q\), as in (2.3); the printed 1 in (5.6) is replaced by the direct base-matrix computation. The controlled factorization ends at \(\Gamma_{s-1}\), the last defined factor. Each correction is checked against the displayed construction and its explicit entry calculation.

The functionals lie in the full Banach dual and use one fixed cofinite ultrafilter. Finite trace/tail pairings are constructed explicitly. The block norm proof covers infinite Hilbert factors by finite-dimensional spans; only nonzero orthogonal blocks enter its maximum, with value0 for an empty active family.

## Existing mathematics reused

- [Bounded operators](../roadmap/Analysis/operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md) and [complete operator spaces](../roadmap/Analysis/operator-theory/bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md).
- [The Hilbert isometry theorem](../roadmap/Analysis/hilbert-spaces/separable-hilbert-spaces/separable-hilbert-iso-l2.md), [finite-dimensional orthonormal bases](../roadmap/Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md), [Cauchy–Schwarz](../roadmap/Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), and [orthogonal projection bounds](../roadmap/Analysis/hilbert-spaces/orthogonal-projections/orthogonal-projection-norm-bound.md).
- [Banach projective tensors](../roadmap/Analysis/banach-spaces/tensor-products/banach-projective-tensor-product.md) and the [existing tensor-trace obstruction](../roadmap/Analysis/banach-spaces/geometry-of-banach-spaces/approximation-property/tensor-trace-obstructions/README.md).

The existing real matrix singular-value nuclear norm and the real spectral/nuclear duality claim retain their canonical pages and implementations. This slice needs the complex finite projective matrix construction and its explicit presentations; it makes no change to those real SVD targets.

## Source-qualified articles

- [The Szankowski proof](../roadmap/Analysis/banach-spaces/geometry-of-banach-spaces/approximation-property/szankowski-counterexample/README.md).
- [Scalar comparison](../roadmap/Analysis/banach-spaces/geometry-of-banach-spaces/approximation-property/scalar-restriction/real-complex-approximation-property.md).
- [Ultrafilter helpers](../roadmap/Topology/compactness/ultrafilters/README.md).

## Native companions

- The mathlib community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [cofinite ultrafilter constructor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Ultrafilter/Basic.lean#L93) and [compactness criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Compact.lean#L137). The exact upstream declarations and source proofs are reused. No project Lean declaration is added.
