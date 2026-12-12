/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # Coulson's integral formula for total π-electron energy -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- The Coulson integrand `x ↦ ∑_j λ_j / (λ_j - i x)` on the real line, the adjacency eigenvalues
`λ_j` taken with multiplicity. A term with `λ_j = 0` is `0` (Lean's `0 / z = 0`, also at `x = 0`),
matching the source's convention; for `x ≠ 0` it equals `n - i x φ'(G, i x) / φ(G, i x)`.

Source: C. A. Coulson, *On the calculation of the energy in unsaturated hydrocarbon molecules*,
Math. Proc. Cambridge Philos. Soc. 36 (1940) 201–203, https://doi.org/10.1017/s0305004100017175. -/
noncomputable def coulsonIntegrand {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) : ℂ :=
  ∑ v, (adjEigenvalues G v : ℂ) / ((adjEigenvalues G v : ℂ) - Complex.I * (x : ℂ))

/-- The real form of the Coulson integrand,
`x⁻² ln [(∑_{j ≥ 0} (-1)^j a_{2j} x^(2j))² + (∑_{j ≥ 0} (-1)^j a_{2j+1} x^(2j+1))²]` for `x ≠ 0`,
with `a_k` the coefficients of `φ(G, x) = ∑_k a_k x^(n-k)` (`charpolyCoeff`, zero for `k > n`),
extended at `x = 0` by the value `2 |E|`, twice the number of edges.

Source: Coulson, Math. Proc. Cambridge Philos. Soc. 36 (1940) 201–203,
https://doi.org/10.1017/s0305004100017175. -/
noncomputable def coulsonRealIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) : ℝ :=
  if x = 0 then 2 * (G.edgeFinset.card : ℝ) else
    (x ^ 2)⁻¹ * Real.log
      ((∑ j ∈ Finset.range (Fintype.card V + 1),
          (-1 : ℝ) ^ j * charpolyCoeff G (2 * j) * x ^ (2 * j)) ^ 2 +
        (∑ j ∈ Finset.range (Fintype.card V + 1),
          (-1 : ℝ) ^ j * charpolyCoeff G (2 * j + 1) * x ^ (2 * j + 1)) ^ 2)

/-- **Coulson's integral formula (complex form).** Let `G` be a finite simple graph with `n`
vertices, adjacency matrix `A`, characteristic polynomial `φ(G, x) = det (x I - A)` (here over `ℂ`)
and energy `E(G) = ∑ |λ_j|`. Then:

* for `x ≠ 0`, `φ(G, i x) ≠ 0` and the integrand `∑_j λ_j / (λ_j - i x)` equals
  `n - i x φ'(G, i x) / φ(G, i x)`;
* the integrand is continuous on `ℝ`, with value `rank A` at `x = 0` (the removable singularity of
  `n - i x φ' / φ` at `0`);
* it is (absolutely) integrable on `ℝ`, which uses `tr A = 0`;
* `E(G) = (1 / π) ∫_{-∞}^{∞} (n - i x φ'(G, i x) / φ(G, i x)) dx`.

The statement also holds for the empty graph, so the source's `n ≥ 1` is not needed.

Sources: C. A. Coulson, *On the calculation of the energy in unsaturated hydrocarbon molecules*,
Math. Proc. Cambridge Philos. Soc. 36(2) (1940) 201–203, https://doi.org/10.1017/s0305004100017175;
Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted coulson_integral_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ x : ℝ, x ≠ 0 →
      (G.adjMatrix ℂ).charpoly.eval (Complex.I * (x : ℂ)) ≠ 0 ∧
      coulsonIntegrand G x = (Fintype.card V : ℂ) - Complex.I * (x : ℂ) *
        (Polynomial.derivative (G.adjMatrix ℂ).charpoly).eval (Complex.I * (x : ℂ)) /
          (G.adjMatrix ℂ).charpoly.eval (Complex.I * (x : ℂ))) ∧
      Continuous (coulsonIntegrand G) ∧
      coulsonIntegrand G 0 = ((G.adjMatrix ℝ).rank : ℂ) ∧
      MeasureTheory.Integrable (coulsonIntegrand G) ∧
      (graphEnergy G : ℂ) = (1 / (Real.pi : ℂ)) * ∫ x : ℝ, coulsonIntegrand G x

/-- **Coulson's integral formula (real form).** With `a_k` the coefficients of
`φ(G, x) = ∑_{k=0}^{n} a_k x^(n-k)`, the function
`x⁻² ln [(∑_j (-1)^j a_{2j} x^(2j))² + (∑_j (-1)^j a_{2j+1} x^(2j+1))²]`, extended at `0` by
`2 |E|` (`coulsonRealIntegrand`), is continuous on `ℝ` (so the unextended expression tends to
`2 |E|` as `x → 0`), integrable on `ℝ`, and
`E(G) = (1 / (2 π)) ∫_{-∞}^{∞} coulsonRealIntegrand G x dx`.

Sources: Coulson, Math. Proc. Cambridge Philos. Soc. 36(2) (1940) 201–203,
https://doi.org/10.1017/s0305004100017175; Gutman and Polansky, *Mathematical Concepts in Organic
Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted coulson_integral_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (coulsonRealIntegrand G) ∧
      MeasureTheory.Integrable (coulsonRealIntegrand G) ∧
      graphEnergy G = (1 / (2 * Real.pi)) * ∫ x : ℝ, coulsonRealIntegrand G x

end WantedExt.Chemistry.SpectralMolecularGraphTheory
