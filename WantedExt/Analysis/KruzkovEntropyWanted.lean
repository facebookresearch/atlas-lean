/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import WantedExt.Analysis.ScalarConservationLawWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Kružkov entropy solutions of scalar conservation laws

The entropy formulation of the Cauchy problem for a multidimensional scalar
conservation law: bounded solutions satisfying the Kružkov inequalities against
all constant states and attaining the initial data in `L¹_loc`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.ScalarConservationLawWanted (spacetimePoint)

@[expose] public section

namespace MathlibExt.Analysis.KruzkovEntropyWanted

/-- **Kružkov entropy solution of a scalar conservation law.** Let `n ≥ 1`, `T > 0`,
let `F : ℝ → ℝⁿ` be locally Lipschitz and let `u₀ ∈ L^∞(ℝⁿ)`. This bundles the
predicate "`u : ℝⁿ → ℝ → ℝ` with `u ∈ L^∞(ℝⁿ × (0, T))` is a Kružkov entropy solution of the
Cauchy problem `∂ₜu + divₓ F(u) = 0` in `ℝⁿ × (0, T)` with `u(·, 0) = u₀`": `P` holds
exactly when, for every constant `k ∈ ℝ` and every nonnegative test function
`φ ∈ C_c^∞(ℝⁿ × (0, T))`,
`∫₀ᵀ ∫ (|u - k| ∂ₜφ + sgn(u - k) (F(u) - F(k)) · ∇ₓφ) dx dt ≥ 0`, and the initial
data is attained in `L¹_loc`: there is a null set `N ⊂ (0, T)` such that for every
`R > 0`, `∫_{|x| ≤ R} |u(x, t) - u₀(x)| dx → 0` as `t → 0⁺` with `t ∉ N`.
The null set is named `N` since `E` denotes Euclidean space. The page allows the flux
`F` to be `C¹` or locally Lipschitz; following `IsIntegralWeakSolution`, only the
locally Lipschitz case is stated. Space-time is `E (n + 1)` with time first
(`spacetimePoint`); interior test functions are `IsTestFunctionOn {z | z 0 ∈ Ioo 0 T}`.
Integrals are Lebesgue integrals, taken to be `0` when the integrand is not integrable.

Sources: S. N. Kružkov, First order quasilinear equations in several independent
variables, _Math. USSR-Sb._ 10 (1970), 217–243, Section 2, Definition 1, pp. 222–223
(https://doi.org/10.1070/SM1970v010n02ABEH002156); C. M. Dafermos, _Hyperbolic
Conservation Laws in Continuum Physics_, 4th ed., Springer, 2016, Section 6.2,
pp. 151–153 (https://doi.org/10.1007/978-3-662-49451-6). -/
public def_wanted IsKruzkovEntropySolution {n : ℕ} (T : ℝ) (F : ℝ → E n) (u₀ : E n → ℝ)
    (u : E n → ℝ → ℝ) : { P : Prop //
      P ↔ (1 ≤ n ∧
        0 < T ∧
        LocallyLipschitz F ∧
        MemLp u₀ ∞ volume ∧
        MemLp (Function.uncurry u) ∞ (volume.prod (volume.restrict (Ioo 0 T))) ∧
        (∀ k : ℝ, ∀ φ : E (n + 1) → ℝ,
          IsTestFunctionOn {z | z 0 ∈ Ioo 0 T} φ →
          (∀ z, 0 ≤ φ z) →
          0 ≤ ∫ t in Ioo 0 T, ∫ x,
            (|u x t - k| * partialDeriv 0 φ (spacetimePoint x t) +
              Real.sign (u x t - k) *
                ∑ i, (F (u x t) i - F k i) * partialDeriv i.succ φ (spacetimePoint x t))) ∧
        ∃ N : Set ℝ, N ⊆ Ioo 0 T ∧ volume N = 0 ∧
          ∀ R : ℝ, 0 < R →
            Tendsto (fun t => ∫ x in {x | ‖x‖ ≤ R}, |u x t - u₀ x|)
              (𝓝[>] 0 ⊓ 𝓟 Nᶜ) (𝓝 0)) }

end MathlibExt.Analysis.KruzkovEntropyWanted
