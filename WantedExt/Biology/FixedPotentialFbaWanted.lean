/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SystemsBiology
public import Domains.Biology.Dynamics.ThermodynamicallyFeasibleFlux
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs

/-!
# Flux balance with fixed chemical potentials

With the chemical potentials fixed in advance, thermodynamic feasibility only
tightens the flux bounds: the thermodynamically constrained problem is an
ordinary flux balance problem with tightened bounds (`tightenedLower`,
`tightenedUpper`) and inherits attainment, strong duality and concavity of the
optimal value.
-/

@[expose] public section

open Matrix

namespace WantedExt.Biology.FixedPotentialFbaWanted

open MathlibExt.Biology.Dynamics.SystemsBiology
open WantedExt.Biology.ThermodynamicallyFeasibleFluxWanted

open Classical in
/-- The lower flux bounds tightened by fixed chemical potentials `μ`: `l` outside
the internal reactions `I`; for `r ∈ I` with Gibbs energy `(Sᵀ *ᵥ μ) r`, `l r`
when the energy is positive and `max (l r) 0` otherwise. -/
noncomputable def tightenedLower {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (I : Set (Fin n)) (μ : Fin m → ℝ) (l : Fin n → ℝ) : Fin n → ℝ :=
  fun r => if r ∈ I then (if 0 < (Sᵀ *ᵥ μ) r then l r else max (l r) 0) else l r

open Classical in
/-- The upper flux bounds tightened by fixed chemical potentials `μ`: `u` outside
the internal reactions `I`; for `r ∈ I` with Gibbs energy `(Sᵀ *ᵥ μ) r`, `u r`
when the energy is negative and `min (u r) 0` otherwise. -/
noncomputable def tightenedUpper {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (I : Set (Fin n)) (μ : Fin m → ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun r => if r ∈ I then (if (Sᵀ *ᵥ μ) r < 0 then u r else min (u r) 0) else u r

/-- **Flux balance with fixed chemical potentials is a bounded linear program.**
With the chemical potentials `μ` fixed in advance, thermodynamic feasibility only
tightens the flux bounds: the feasible fluxes that are thermodynamically feasible
for `μ` are exactly the feasible set of the ordinary flux balance problem with
bounds `tightenedLower` and `tightenedUpper`; when that tightened feasible set is
nonempty, the maximum is attained and strong duality holds; the optimal value is
concave in the right-hand side over the right-hand sides whose tightened feasible
set is nonempty; and the tightened problem is empty when some tightened lower
bound exceeds its upper bound.

Source: A. Kümmel, S. Panke and M. Heinemann, "Systematic assignment of
thermodynamic constraints in metabolic network models", BMC Bioinformatics 7
(2006), article 512, doi:10.1186/1471-2105-7-512, Results, Equation (1) and
"Thermodynamic facts-based assignment" (the reaction Gibbs energy and the
direction rule only; the paper does not state the linear-program conclusions). -/
theorem_wanted fixedPotentialFba_spec {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin n)) (μ : Fin m → ℝ)
    (l u c : Fin n → ℝ) (b : Fin m → ℝ) :
    ({v : Fin n → ℝ | v ∈ fbaFeasible S l u b ∧
        IsThermodynamicallyFeasibleFor S I μ v} =
      fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b) ∧
    ((fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b).Nonempty →
      ∃ v ∈ fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b,
        fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c b = c ⬝ᵥ v ∧
        ∀ w ∈ fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b,
          c ⬝ᵥ w ≤ c ⬝ᵥ v) ∧
    ((fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b).Nonempty →
      ∃ y α β, fbaDualFeasible S c y α β ∧
        fbaDualValue (tightenedLower S I μ l) (tightenedUpper S I μ u) b y α β =
          fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c b) ∧
    (∀ b₁ b₂ : Fin m → ℝ,
      (fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b₁).Nonempty →
      (fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b₂).Nonempty →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t * fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c b₁ +
          (1 - t) * fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c b₂ ≤
          fbaValue S (tightenedLower S I μ l) (tightenedUpper S I μ u) c
            (t • b₁ + (1 - t) • b₂)) ∧
    ((∃ r : Fin n, tightenedUpper S I μ u r < tightenedLower S I μ l r) →
      fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b = ∅) ∧
    (∀ r ∈ I, 0 < (Sᵀ *ᵥ μ) r → 0 < l r →
      fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b = ∅)

end WantedExt.Biology.FixedPotentialFbaWanted
