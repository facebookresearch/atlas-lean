/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ConstantInfluxCompetition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tests for the constant-influx normal–tumour competition model: one parameter set in each
regime (cure, bistability, cancer) with exact equilibria, discriminant signs, Jacobian traces and
determinants, the Dulac divergence, and solutions on the invariant `N`-axis.

All three parameter sets take `r_N = μ_N = r_A = K_A = 1` and `μ_A = ε_A = 0`, so that
`l_A = β₁th = β₃th = 1`, `a = β₁`, `b = 1 - β₁`, `c = β₃ - 1` and `η = β₃ - 1`. -/

@[expose] public section

open Domains.Biology.CancerGenomics.ConstantInfluxCompetition Filter
open MathlibExt.Biology.Dynamics.PlanarStability

namespace DomainsTest.Biology.CancerGenomics.ConstantInfluxCompetition

/-- Unit parameters with tissue response `β₃` and damage `β₁`. -/
noncomputable def unit (β₁ β₃ : ℝ) (h₁ : 0 < β₁) (h₃ : 0 < β₃) : Params where
  rN := 1
  μN := 1
  rA := 1
  KA := 1
  μA := 0
  εA := 0
  β₁ := β₁
  β₃ := β₃
  rN_pos := one_pos
  μN_pos := one_pos
  rA_pos := one_pos
  KA_pos := one_pos
  μA_nonneg := le_rfl
  εA_nonneg := le_rfl
  β₁_pos := h₁
  β₃_pos := h₃
  lA_pos := by norm_num

/-- Cure: `β₃ = 2 > β₃th = 1` and `β₁ = 2 < β₁Δth = 3 + 2 √2`. -/
noncomputable def cure : Params := unit 2 2 (by norm_num) (by norm_num)

/-- Cure with weak damage: `β₃ = 2` and `β₁ = 1 / 2 < β₁th = 1`. -/
noncomputable def cureWeak : Params := unit (1 / 2) 2 (by norm_num) (by norm_num)

/-- Bistability: `β₃ = 2` and `β₁ = 6 > β₁Δth = 3 + 2 √2`. -/
noncomputable def bistable : Params := unit 6 2 (by norm_num) (by norm_num)

/-- Cancer: `β₃ = 1 / 2 < β₃th = 1` and `β₁ = 3 / 4`. -/
noncomputable def cancer : Params := unit (3 / 4) (1 / 2) (by norm_num) (by norm_num)

section Unit

variable {β₁ β₃ : ℝ} {h₁ : 0 < β₁} {h₃ : 0 < β₃}

theorem unit_lA : (unit β₁ β₃ h₁ h₃).lA = 1 := by rw [Params.lA]; norm_num [unit]

theorem unit_β₁th : (unit β₁ β₃ h₁ h₃).β₁th = 1 := by rw [Params.β₁th, unit_lA]; norm_num [unit]

theorem unit_β₃th : (unit β₁ β₃ h₁ h₃).β₃th = 1 := by rw [Params.β₃th, unit_lA]; norm_num [unit]

theorem unit_η : (unit β₁ β₃ h₁ h₃).η = β₃ - 1 := by
  rw [Params.η, unit_lA, unit_β₃th]; norm_num [unit]

theorem unit_a : (unit β₁ β₃ h₁ h₃).a = β₁ := by norm_num [Params.a, unit]

theorem unit_b : (unit β₁ β₃ h₁ h₃).b = 1 - β₁ := by
  rw [Params.b, unit_lA, unit_β₁th]; norm_num [unit]

theorem unit_c : (unit β₁ β₃ h₁ h₃).c = β₃ - 1 := by rw [Params.c, unit_β₃th]; norm_num [unit]

theorem unit_disc : (unit β₁ β₃ h₁ h₃).disc = (1 - β₁) ^ 2 - 4 * β₁ * (β₃ - 1) := by
  rw [Params.disc, unit_a, unit_b, unit_c]

theorem unit_β₁Δth : (unit β₁ β₃ h₁ h₃).β₁Δth = 1 + 2 * (β₃ - 1) + 2 * √((β₃ - 1) * β₃) := by
  rw [Params.β₁Δth, unit_β₁th, unit_η]; ring_nf

theorem unit_field (x : Fin 2 → ℝ) :
    (unit β₁ β₃ h₁ h₃).field x = ![1 - x 0 - β₁ * x 0 * x 1, x 1 * (1 - x 1) - β₃ * x 0 * x 1] := by
  funext i; fin_cases i <;> simp [Params.field, Params.fieldN, Params.fieldA, unit]

theorem unit_boxUpper : (unit β₁ β₃ h₁ h₃).boxUpper = ![1, 1] := by
  rw [Params.boxUpper, unit_lA]; simp [unit]

theorem unit_jacobian (x : Fin 2 → ℝ) : (unit β₁ β₃ h₁ h₃).jacobian x =
    !![-(1 + β₁ * x 1), -(β₁ * x 0); -(β₃ * x 1), 1 - 2 * x 1 - β₃ * x 0] := by
  rw [Params.jacobian, unit_lA]; simp [unit]

end Unit

/-! ### The thresholds -/

example : cure.β₃th = 1 ∧ cure.β₁th = 1 ∧ cure.η = 1 ∧ cure.β₁Δth = 3 + 2 * √2 := by
  refine ⟨unit_β₃th, unit_β₁th, by rw [cure, unit_η]; norm_num, ?_⟩
  rw [cure, unit_β₁Δth]; norm_num

theorem sqrt_two_lt : √2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cure_regime : cure.β₃th < cure.β₃ ∧ cure.β₁th < cure.β₁ ∧ cure.β₁ < cure.β₁Δth := by
  refine ⟨by rw [cure, unit_β₃th]; norm_num [unit], by rw [cure, unit_β₁th]; norm_num [unit], ?_⟩
  rw [cure, unit_β₁Δth]; norm_num [unit]; nlinarith [Real.sqrt_nonneg 2]

theorem cureWeak_regime : cureWeak.β₃th < cureWeak.β₃ ∧ cureWeak.β₁ < cureWeak.β₁Δth := by
  refine ⟨by rw [cureWeak, unit_β₃th]; norm_num [unit], ?_⟩
  rw [cureWeak, unit_β₁Δth]; norm_num [unit]; nlinarith [Real.sqrt_nonneg 2]

theorem bistable_regime : bistable.β₃th < bistable.β₃ ∧ bistable.β₁Δth < bistable.β₁ := by
  refine ⟨by rw [bistable, unit_β₃th]; norm_num [unit], ?_⟩
  rw [bistable, unit_β₁Δth]; norm_num [unit]; linarith [sqrt_two_lt]

theorem cancer_regime : cancer.β₃ < cancer.β₃th := by
  rw [cancer, unit_β₃th]; norm_num [unit]

/-! ### Discriminant signs and exact roots -/

example : cure.disc = -7 := by rw [cure, unit_disc]; norm_num

example : cure.disc < 0 := cure.disc_neg cure_regime.1 cure_regime.2.1 cure_regime.2.2

example : cureWeak.disc = -7 / 4 := by rw [cureWeak, unit_disc]; norm_num

theorem bistable_disc : bistable.disc = 1 := by rw [bistable, unit_disc]; norm_num

theorem cancer_disc : cancer.disc = 25 / 16 := by rw [cancer, unit_disc]; norm_num

example : 0 < bistable.disc := bistable.disc_pos_of_β₁Δth_lt bistable_regime.1 bistable_regime.2

example : 0 < cancer.disc := cancer.disc_pos_of_β₃_lt cancer_regime

/-- The discriminant vanishes exactly at `β₁ = β₁Δth`: with `β₃ = 2`, at `β₁ = 3 + 2 √2`. -/
example : (unit (3 + 2 * √2) 2 (by positivity) (by norm_num)).disc = 0 := by
  rw [Params.disc_eq_zero_iff _ (by rw [unit_β₃th]; norm_num [unit])
    (by rw [unit_β₁th]; norm_num [unit]; nlinarith [Real.sqrt_nonneg 2]), unit_β₁Δth]
  norm_num [unit]

theorem bistable_A₁ : bistable.A₁ = 1 / 3 := by
  rw [Params.A₁, bistable_disc, bistable, unit_a, unit_b]; norm_num

theorem bistable_A₂ : bistable.A₂ = 1 / 2 := by
  rw [Params.A₂, bistable_disc, bistable, unit_a, unit_b]; norm_num

theorem sqrt_cancer_disc : √cancer.disc = 5 / 4 := by
  rw [cancer_disc, show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem cancer_A₁ : cancer.A₁ = -1 := by
  rw [Params.A₁, sqrt_cancer_disc, cancer, unit_a, unit_b]; norm_num

theorem cancer_A₂ : cancer.A₂ = 2 / 3 := by
  rw [Params.A₂, sqrt_cancer_disc, cancer, unit_a, unit_b]; norm_num

theorem bistable_P₁ : bistable.P₁ = ![1 / 3, 1 / 3] := by
  rw [Params.P₁, Params.tumourN, bistable_A₁]; norm_num [bistable, unit]

theorem bistable_P₂ : bistable.P₂ = ![1 / 4, 1 / 2] := by
  rw [Params.P₂, Params.tumourN, bistable_A₂]; norm_num [bistable, unit]

theorem cancer_P₂ : cancer.P₂ = ![2 / 3, 2 / 3] := by
  rw [Params.P₂, Params.tumourN, cancer_A₂]; norm_num [cancer, unit]

example : cure.P₀ = ![1, 0] := by simp [Params.P₀, cure, unit]

/-! ### Equilibria in each regime -/

/-- The equilibria found by direct computation are zeros of the field. -/
example : bistable.field ![1 / 3, 1 / 3] = 0 := by
  rw [bistable, unit_field]; funext i; fin_cases i <;> norm_num

example : bistable.field ![1 / 4, 1 / 2] = 0 := by
  rw [bistable, unit_field]; funext i; fin_cases i <;> norm_num

example : cancer.field ![2 / 3, 2 / 3] = 0 := by
  rw [cancer, unit_field]; funext i; fin_cases i <;> norm_num

/-- A point that is not an equilibrium. -/
example : bistable.field ![1, 1] ≠ 0 := by
  rw [bistable, unit_field]; intro h; have := congrFun h 0; norm_num at this

/-- Regime 1: `(1, 0)` is the only equilibrium with `A ≥ 0`. -/
example (x : Fin 2 → ℝ) (hx : 0 ≤ x 1) : cure.field x = 0 ↔ x = ![1, 0] := by
  rw [(cure.equilibria_regime_one cure_regime.1 cure_regime.2.2).2 x hx]
  simp [Params.P₀, cure, unit]

example (x : Fin 2 → ℝ) (hx : 0 ≤ x 1) : cureWeak.field x = 0 ↔ x = ![1, 0] := by
  rw [(cureWeak.equilibria_regime_one cureWeak_regime.1 cureWeak_regime.2).2 x hx]
  simp [Params.P₀, cureWeak, unit]

/-- Regime 2: exactly `(1, 0)`, `(1/3, 1/3)` and `(1/4, 1/2)`. -/
example (x : Fin 2 → ℝ) (hx : 0 ≤ x 1) :
    bistable.field x = 0 ↔ x = ![1, 0] ∨ x = ![1 / 3, 1 / 3] ∨ x = ![1 / 4, 1 / 2] := by
  rw [(bistable.equilibria_regime_two bistable_regime.1 bistable_regime.2).2.2.2.1 x hx,
    bistable_P₁, bistable_P₂]
  simp [Params.P₀, bistable, unit]

/-- Regime 3: exactly `(1, 0)` and `(2/3, 2/3)`; the negative root `A₁ = -1` is discarded. -/
example (x : Fin 2 → ℝ) (hx : 0 ≤ x 1) :
    cancer.field x = 0 ↔ x = ![1, 0] ∨ x = ![2 / 3, 2 / 3] := by
  rw [(cancer.equilibria_regime_three cancer_regime).2.2.2.1 x hx, cancer_P₂]
  simp [Params.P₀, cancer, unit]

/-- The nonnegativity hypothesis matters: in regime 3 the negative root gives the equilibrium
`(r_N / (μ_N + β₁ A₁), A₁) = (4, -1)` with `A < 0`. -/
example : cancer.field ![4, -1] = 0 := by
  rw [cancer, unit_field]; funext i; fin_cases i <;> norm_num

/-! ### Linearization -/

example : (cure.jacobian cure.P₀).trace = -2 ∧ (cure.jacobian cure.P₀).det = 1 ∧
    (cure.jacobian cure.P₀).IsHurwitz := by
  obtain ⟨htr, hdet, -, hstab, -⟩ := cure.jacobian_P₀
  refine ⟨?_, ?_, (hstab cure_regime.1).2.2⟩
  · rw [htr, cure, unit_β₃th]; norm_num [unit]
  · rw [hdet, cure, unit_β₃th]; norm_num [unit]

/-- The eigenvalues at `P₀` in the cure regime are `-1` and `-1`. -/
example (z : ℂ) : z ∈ spectrum ℂ ((cure.jacobian cure.P₀).map (algebraMap ℝ ℂ)) ↔ z = -1 := by
  rw [cure.jacobian_P₀.2.2.1 z, cure, unit_β₃th]; norm_num [unit]

example : (cancer.jacobian cancer.P₀).det = -1 / 2 ∧
    linearType (cancer.jacobian cancer.P₀).trace (cancer.jacobian cancer.P₀).det = .saddle := by
  obtain ⟨-, hdet, -, -, hsad⟩ := cancer.jacobian_P₀
  refine ⟨?_, (hsad cancer_regime).2⟩
  rw [hdet, cancer, unit_β₃th]; norm_num [unit]

theorem bistable_jacobian_P₁ : bistable.jacobian bistable.P₁ = !![-3, -2; -2 / 3, -1 / 3] := by
  rw [bistable_P₁, bistable, unit_jacobian]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

theorem bistable_jacobian_P₂ : bistable.jacobian bistable.P₂ = !![-4, -3 / 2; -1, -1 / 2] := by
  rw [bistable_P₂, bistable, unit_jacobian]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- The saddle `P₁`: determinant `-A₁ √Δ = -1/3`, found both from the theorem and by direct
computation. -/
example : (bistable.jacobian bistable.P₁).det = -1 / 3 ∧
    linearType (bistable.jacobian bistable.P₁).trace (bistable.jacobian bistable.P₁).det =
      .saddle := by
  have hA : 0 < bistable.A₁ := by rw [bistable_A₁]; norm_num
  obtain ⟨-, hdet, -, hsad⟩ := bistable.jacobian_P₁ (by rw [bistable_disc]; norm_num) hA
  refine ⟨?_, hsad⟩
  rw [hdet, bistable_A₁, bistable_disc, Real.sqrt_one]; norm_num

example : (bistable.jacobian bistable.P₁).det = -1 / 3 := by
  rw [bistable_jacobian_P₁, Matrix.det_fin_two_of]; norm_num

/-- The stable node `P₂`: trace `-9/2`, determinant `A₂ √Δ = 1/2`. -/
example : (bistable.jacobian bistable.P₂).trace = -9 / 2 ∧
    (bistable.jacobian bistable.P₂).det = 1 / 2 ∧ (bistable.jacobian bistable.P₂).IsHurwitz := by
  have hA : 0 < bistable.A₂ := by rw [bistable_A₂]; norm_num
  obtain ⟨-, -, hdet, -, hH⟩ := bistable.jacobian_P₂ (by rw [bistable_disc]; norm_num) hA
  refine ⟨?_, ?_, hH⟩
  · rw [bistable_jacobian_P₂, Matrix.trace_fin_two_of]; norm_num
  · rw [hdet, bistable_A₂, bistable_disc, Real.sqrt_one]; norm_num

example : (cancer.jacobian cancer.P₂).det = 5 / 6 ∧ (cancer.jacobian cancer.P₂).IsHurwitz := by
  have hA : 0 < cancer.A₂ := by rw [cancer_A₂]; norm_num
  obtain ⟨-, -, hdet, -, hH⟩ := cancer.jacobian_P₂ (cancer.disc_pos_of_β₃_lt cancer_regime) hA
  refine ⟨?_, hH⟩
  rw [hdet, cancer_A₂, sqrt_cancer_disc]; norm_num

example : bistable.IsLocallyAsymptoticallyStable bistable.P₀ ∧
    bistable.IsLocallyAsymptoticallyStable bistable.P₂ :=
  ⟨bistable.isLocallyAsymptoticallyStable_P₀ bistable_regime.1,
    bistable.isLocallyAsymptoticallyStable_P₂ (by rw [bistable_disc]; norm_num)
      (by rw [bistable_A₂]; norm_num)⟩

/-! ### The Dulac function -/

example : cure.dulacDivergence 1 1 = -2 := by norm_num [Params.dulacDivergence, cure, unit]

example : deriv (fun n => bistable.dulacN n 2) 1 + deriv (fun a => bistable.dulacA 1 a) 2 =
    -3 / 2 := by
  rw [bistable.dulac_divergence one_ne_zero two_ne_zero]
  norm_num [Params.dulacDivergence, bistable, unit]

example : cancer.dulacDivergence (1 / 2) 3 < 0 :=
  cancer.dulacDivergence_neg (by norm_num) (by norm_num)

/-- The divergence is not negative off the positive quadrant: at `N = 1`, `A = -1/2` with unit
parameters it is `1`. -/
example : cure.dulacDivergence 1 (-1 / 2) = 1 := by
  norm_num [Params.dulacDivergence, cure, unit]

/-! ### The comparison box and solutions -/

example : bistable.boxUpper = ![1, 1] := by rw [bistable, unit_boxUpper]

example : bistable.P₂ ∈ Set.Icc 0 bistable.boxUpper :=
  bistable.mem_box_of_field_eq_zero
    (bistable.jacobian_P₂ (by rw [bistable_disc]; norm_num) (by rw [bistable_A₂]; norm_num)).1
    (by rw [bistable_P₂]; norm_num)

/-- The constant curve at `P₀` is a forward solution: the solution notion is satisfiable. -/
example : cure.IsSolution fun _ => cure.P₀ := fun t _ => by
  rw [cure.field_P₀]; exact hasDerivAt_const t _

example : ∃ x, bistable.IsSolution x ∧ x 0 = ![5, 3] :=
  bistable.exists_isSolution (by intro i; fin_cases i <;> norm_num)

/-- A solution starting on the `N`-axis stays on it and converges to `P₀ = (1, 0)`. -/
example (x : ℝ → Fin 2 → ℝ) (hx : cancer.IsSolution x) (h0 : x 0 = ![3, 0]) :
    Tendsto x atTop (nhds ![1, 0]) := by
  have := (hx.tendsto_P₀_of_A_eq_zero cancer (by simp [h0]) (by simp [h0])).2
  simpa [Params.P₀, cancer, unit] using this

open WantedExt.Biology.CancerGenomics.ConstantInfluxCompetitionWanted

-- Global attraction includes initial points on the normal-cell-free face, outside the box.
example (x : ℝ → Fin 2 → ℝ) (hx : cure.IsSolution x) (h0 : x 0 = ![0, 4]) :
    Tendsto x atTop (nhds ![1, 0]) := by
  have hg := ((equilibrium_regimes cure).1 cure_regime.1 cure_regime.2.2).2.2
  have hq : ![(0 : ℝ), 4] ∈ Set.Ici (0 : Fin 2 → ℝ) := by intro i; fin_cases i <;> norm_num
  simpa [Params.P₀, cure, unit] using hg hq x hx h0

-- The same boundary face belongs to the tumour basin in regime III when tumour cells are present.
example (x : ℝ → Fin 2 → ℝ) (hx : cancer.IsSolution x) (h0 : x 0 = ![0, 4]) :
    Tendsto x atTop (nhds ![2 / 3, 2 / 3]) := by
  have hg := ((equilibrium_regimes cancer).2.2 cancer_regime).2.2
  have hq : 0 ≤ (![(0 : ℝ), 4] : Fin 2 → ℝ) := by intro i; fin_cases i <;> norm_num
  simpa [cancer_P₂] using hg ⟨hq, by norm_num⟩ x hx h0

-- The tumour-free axis is genuinely excluded from the basin in regime III.
example : (![(3 : ℝ), 0] : Fin 2 → ℝ) ∉ cancer.basin cancer.P₂ := by
  intro h
  obtain ⟨x, hx, h0⟩ := cancer.exists_isSolution (x₀ := ![3, 0])
    (by intro i; fin_cases i <;> norm_num)
  have hlim := (hx.tendsto_P₀_of_A_eq_zero cancer (by simp [h0]) (by simp [h0])).2
  have he := congrFun (tendsto_nhds_unique hlim (h x hx h0)) 1
  norm_num [Params.P₀, cancer_P₂] at he

-- The two sink basins both accumulate at the concrete saddle, although neither attracts it.
example : (![(1 / 3 : ℝ), 1 / 3] : Fin 2 → ℝ) ∈
    closure (bistable.basin bistable.P₀ ∩ Set.Ici 0) ∩
      closure (bistable.basin bistable.P₂ ∩ Set.Ici 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, hboundary, γ, I, -, hi, -, -, hγ, hw⟩ :=
    (equilibrium_regimes bistable).2.1 bistable_regime.1 bistable_regime.2
  have hmem := Set.mem_image_of_mem γ (interior_subset hi)
  rw [hw, hboundary, hγ, bistable_P₁] at hmem
  exact ⟨hmem.1.2, hmem.2⟩

end DomainsTest.Biology.CancerGenomics.ConstantInfluxCompetition
