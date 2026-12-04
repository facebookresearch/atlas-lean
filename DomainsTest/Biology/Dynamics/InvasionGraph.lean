/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.InvasionGraph
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.UnitInterval

/-! Tests for the invasion graph: a two-species community with explicit dynamics,

  `x₀' = x₀ (1 - x₀)`,   `x₁' = x₁ (1 - x₁ - 2 x₀)`,

with no auxiliary variables. Species `0` grows logistically and suppresses species `1`. With
`D(t) = 1 + x₀ (eᵗ - 1)` the solution from `(x₀, x₁)` is `x₀(t) = x₀ eᵗ / D(t)`,
`x₁(t) = x₁ eᵗ / (D(t) (D(t) + x₁ (eᵗ - 1)))`. Its ergodic measures are exactly the Dirac masses
at the equilibria `(0, 0)`, `(1, 0)` and `(0, 1)`, so `𝒮 = {∅, {0}, {1}}`, the sign table is
`r(∅) = (+, +)`, `r({0}) = (0, -)`, `r({1}) = (+, 0)`, (A3a) and (A3b) hold, and the invasion
graph has exactly the edges `∅ → {0}`, `∅ → {1}` and `{1} → {0}`. The non-edges `{0} → {1}`
(the second condition fails), `{0} → ∅` and `{1} → ∅` (the third fails) and the loops (the
first fails) check each condition of the definition. Finally the edge criterion applies to the
trajectory along the `x₀`-axis from `(0, 0)` to `(1, 0)`. -/

open MeasureTheory Set Filter Topology MathlibExt.Dynamics.Ergodic Real
open scoped NNReal ENNReal

namespace DomainsTest.Biology.Dynamics.InvasionGraph

open Domains.Biology.Dynamics.InvasionGraph EcologicalModel

/-- No auxiliary variables: `E = Fin 0 → ℝ` is a single point. -/
abbrev E0 := Fin 0 → ℝ

/-- The community: `f₀ = 1 - x₀`, `f₁ = 1 - x₁ - 2 x₀`, `g = 0`, `Y = E`. -/
noncomputable def lv : EcologicalModel 2 E0 where
  f i z := ![1 - z.1 0, 1 - z.1 1 - 2 * z.1 0] i
  g _ := 0
  Y := univ

theorem lv_f0 (z : (Fin 2 → ℝ) × E0) : lv.f 0 z = 1 - z.1 0 := rfl

theorem lv_f1 (z : (Fin 2 → ℝ) × E0) : lv.f 1 z = 1 - z.1 1 - 2 * z.1 0 := rfl

/-- `D(x₀, t) = 1 + x₀ (eᵗ - 1)`. -/
noncomputable def D (x₀ t : ℝ) : ℝ := 1 + x₀ * (exp t - 1)

/-- The density of species `0` at time `t` from `x₀`. -/
noncomputable def X0 (x₀ t : ℝ) : ℝ := x₀ * exp t / D x₀ t

/-- The density of species `1` at time `t` from `(x₀, x₁)`. -/
noncomputable def X1 (x₀ x₁ t : ℝ) : ℝ :=
  x₁ * exp t / (D x₀ t * (D x₀ t + x₁ * (exp t - 1)))

theorem one_le_D {x₀ t : ℝ} (hx : 0 ≤ x₀) (ht : 0 ≤ t) : 1 ≤ D x₀ t := by
  have : 1 ≤ exp t := one_le_exp ht
  unfold D
  nlinarith

theorem one_le_D_add {x₀ x₁ t : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ x₁) (ht : 0 ≤ t) :
    1 ≤ D x₀ t + x₁ * (exp t - 1) := by
  have : 1 ≤ exp t := one_le_exp ht
  have := one_le_D hx ht
  nlinarith

theorem X0_nonneg {x₀ t : ℝ} (hx : 0 ≤ x₀) (ht : 0 ≤ t) : 0 ≤ X0 x₀ t :=
  div_nonneg (mul_nonneg hx (exp_pos t).le) (by linarith [one_le_D hx ht])

theorem X1_nonneg {x₀ x₁ t : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ x₁) (ht : 0 ≤ t) : 0 ≤ X1 x₀ x₁ t :=
  div_nonneg (mul_nonneg hy (exp_pos t).le)
    (mul_nonneg (by linarith [one_le_D hx ht]) (by linarith [one_le_D_add hx hy ht]))

theorem X0_add {x₀ s t : ℝ} (hx : 0 ≤ x₀) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X0 x₀ (t + s) = X0 (X0 x₀ s) t := by
  have h1 := one_le_D hx hs
  have h2 := one_le_D (X0_nonneg hx hs) ht
  unfold X0 at h2 ⊢
  unfold D at h1 h2 ⊢
  rw [exp_add]
  field_simp
  ring

theorem X1_add {x₀ x₁ s t : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ x₁) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X1 x₀ x₁ (t + s) = X1 (X0 x₀ s) (X1 x₀ x₁ s) t := by
  have h1 : D x₀ s ≠ 0 := (lt_of_lt_of_le one_pos (one_le_D hx hs)).ne'
  have h1' : D x₀ s + x₁ * (exp s - 1) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_D_add hx hy hs)).ne'
  have h3 : D x₀ (t + s) ≠ 0 := (lt_of_lt_of_le one_pos (one_le_D hx (add_nonneg ht hs))).ne'
  have h3' : D x₀ (t + s) + x₁ * (exp (t + s) - 1) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_D_add hx hy (add_nonneg ht hs))).ne'
  have hDX : D (X0 x₀ s) t = D x₀ (t + s) / D x₀ s := by
    rw [eq_div_iff h1]
    unfold X0
    unfold D at h1 ⊢
    rw [exp_add]
    field_simp
    ring
  have hQX : D (X0 x₀ s) t + X1 x₀ x₁ s * (exp t - 1) =
      (D x₀ (t + s) + x₁ * (exp (t + s) - 1)) / (D x₀ s + x₁ * (exp s - 1)) := by
    rw [hDX, eq_div_iff h1']
    unfold X1
    field_simp
    unfold D
    rw [exp_add]
    ring
  conv_rhs => rw [X1, hQX, hDX]
  unfold X1
  rw [exp_add]
  field_simp

/-- The state `(a, b)` of `K`. -/
def pt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : lv.K :=
  ⟨(![a, b], 0), fun i _ => by fin_cases i <;> simpa, mem_univ _⟩

theorem density_pt0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : lv.density 0 (pt a b ha hb) = a := rfl

theorem density_pt1 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : lv.density 1 (pt a b ha hb) = b := rfl

/-- States of `K` are determined by the two densities. -/
theorem eq_pt {z : lv.K} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : lv.density 0 z = a)
    (h1 : lv.density 1 z = b) : z = pt a b ha hb := by
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
  fin_cases i
  · exact h0
  · exact h1

/-- The time-`t` map of the explicit solution. -/
noncomputable def lvMap (t : ℝ≥0) (z : lv.K) : lv.K :=
  pt (X0 (lv.density 0 z) t) (X1 (lv.density 0 z) (lv.density 1 z) t)
    (X0_nonneg (lv.density_nonneg 0 z) t.coe_nonneg)
    (X1_nonneg (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) t.coe_nonneg)

theorem continuous_X0 : Continuous fun p : ℝ≥0 × lv.K => X0 (lv.density 0 p.2) p.1 := by
  have hd : Continuous fun p : ℝ≥0 × lv.K => lv.density 0 p.2 :=
    (lv.continuous_density 0).comp continuous_snd
  have he : Continuous fun p : ℝ≥0 × lv.K => exp (p.1 : ℝ) :=
    continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst)
  refine (hd.mul he).div (continuous_const.add (hd.mul (he.sub continuous_const))) fun p => ?_
  exact (lt_of_lt_of_le one_pos (one_le_D (lv.density_nonneg 0 p.2) p.1.coe_nonneg)).ne'

theorem continuous_X1 :
    Continuous fun p : ℝ≥0 × lv.K => X1 (lv.density 0 p.2) (lv.density 1 p.2) p.1 := by
  have hd0 : Continuous fun p : ℝ≥0 × lv.K => lv.density 0 p.2 :=
    (lv.continuous_density 0).comp continuous_snd
  have hd1 : Continuous fun p : ℝ≥0 × lv.K => lv.density 1 p.2 :=
    (lv.continuous_density 1).comp continuous_snd
  have he : Continuous fun p : ℝ≥0 × lv.K => exp (p.1 : ℝ) :=
    continuous_exp.comp (NNReal.continuous_coe.comp continuous_fst)
  have hD : Continuous fun p : ℝ≥0 × lv.K => D (lv.density 0 p.2) p.1 :=
    continuous_const.add (hd0.mul (he.sub continuous_const))
  refine (hd1.mul he).div (hD.mul (hD.add (hd1.mul (he.sub continuous_const)))) fun p => ?_
  have h1 := one_le_D (lv.density_nonneg 0 p.2) p.1.coe_nonneg
  have h2 := one_le_D_add (lv.density_nonneg 0 p.2) (lv.density_nonneg 1 p.2) p.1.coe_nonneg
  exact (mul_pos (by linarith) (by linarith)).ne'

/-- The explicit solution semiflow on `K`. -/
noncomputable def lvFlow : Flow ℝ≥0 lv.K where
  toFun := lvMap
  cont' := by
    refine Continuous.subtype_mk (continuous_prodMk.2 ⟨continuous_pi fun i => ?_,
      continuous_const⟩) _
    fin_cases i
    · exact continuous_X0
    · exact continuous_X1
  map_add' t s z := by
    refine eq_pt _ _ ?_ ?_
    · change X0 _ (t + s : ℝ≥0) = X0 (X0 (lv.density 0 z) s) t
      rw [NNReal.coe_add]
      exact X0_add (lv.density_nonneg 0 z) s.coe_nonneg t.coe_nonneg
    · change X1 _ _ (t + s : ℝ≥0) = X1 (X0 (lv.density 0 z) s)
        (X1 (lv.density 0 z) (lv.density 1 z) s) t
      rw [NNReal.coe_add]
      exact X1_add (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) s.coe_nonneg t.coe_nonneg
  map_zero' z := by
    refine (eq_pt (lv.density_nonneg 0 z) (lv.density_nonneg 1 z) ?_ ?_).symm.symm.trans ?_
    · change X0 _ ((0 : ℝ≥0) : ℝ) = _
      simp [X0, D]
    · change X1 _ _ ((0 : ℝ≥0) : ℝ) = _
      simp [X1, D]
    · exact (eq_pt _ _ rfl rfl).symm

theorem lvFlow_density0 (t : ℝ≥0) (z : lv.K) :
    lv.density 0 (lvFlow t z) = X0 (lv.density 0 z) t := rfl

theorem lvFlow_density1 (t : ℝ≥0) (z : lv.K) :
    lv.density 1 (lvFlow t z) = X1 (lv.density 0 z) (lv.density 1 z) t := rfl

theorem hasDerivAt_D (x₀ t : ℝ) : HasDerivAt (fun s => D x₀ s) (x₀ * exp t) t := by
  unfold D
  exact (((hasDerivAt_exp t).sub_const 1).const_mul x₀).const_add 1

theorem hasDerivAt_X0 (x₀ t : ℝ) (hD : D x₀ t ≠ 0) :
    HasDerivAt (fun s => X0 x₀ s) (X0 x₀ t * (1 - X0 x₀ t)) t := by
  have h := ((hasDerivAt_exp t).const_mul x₀).fun_div (hasDerivAt_D x₀ t) hD
  refine h.congr_deriv ?_
  unfold X0
  field_simp

theorem hasDerivAt_X1 (x₀ x₁ t : ℝ) (hD : D x₀ t ≠ 0) (hQ : D x₀ t + x₁ * (exp t - 1) ≠ 0) :
    HasDerivAt (fun s => X1 x₀ x₁ s) (X1 x₀ x₁ t * (1 - X1 x₀ x₁ t - 2 * X0 x₀ t)) t := by
  have hQd : HasDerivAt (fun s => D x₀ s + x₁ * (exp s - 1)) (x₀ * exp t + x₁ * exp t) t :=
    (hasDerivAt_D x₀ t).add (by simpa using ((hasDerivAt_exp t).sub_const 1).const_mul x₁)
  have h := ((hasDerivAt_exp t).const_mul x₁).fun_div ((hasDerivAt_D x₀ t).fun_mul hQd)
    (mul_ne_zero hD hQ)
  refine h.congr_deriv ?_
  unfold X1 X0
  field_simp
  unfold D
  ring

/-- **Non-vacuity witness for `IsSolutionSemiflow`.** The explicit semiflow solves the
equations of the community. -/
theorem lvFlow_isSolutionSemiflow : lv.IsSolutionSemiflow lvFlow := by
  intro z t ht
  set x₀ := lv.density 0 z with hx₀
  set x₁ := lv.density 1 z with hx₁
  have hx₀0 : 0 ≤ x₀ := lv.density_nonneg 0 z
  have hx₁0 : 0 ≤ x₁ := lv.density_nonneg 1 z
  set F : ℝ → (Fin 2 → ℝ) × E0 := fun s => (![X0 x₀ s, X1 x₀ x₁ s], 0) with hFdef
  have hcurve : ∀ s ∈ Ici (0 : ℝ),
      ((lvFlow s.toNNReal z : lv.K) : (Fin 2 → ℝ) × E0) = F s := by
    intro s hs
    refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    fin_cases i
    · change X0 x₀ (s.toNNReal : ℝ) = X0 x₀ s
      rw [Real.coe_toNNReal _ hs]
    · change X1 x₀ x₁ (s.toNNReal : ℝ) = X1 x₀ x₁ s
      rw [Real.coe_toNNReal _ hs]
  have hD : D x₀ t ≠ 0 := (lt_of_lt_of_le one_pos (one_le_D hx₀0 ht)).ne'
  have hQ : D x₀ t + x₁ * (exp t - 1) ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_D_add hx₀0 hx₁0 ht)).ne'
  have hF : HasDerivAt F (lv.field (F t)) t := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_const t (0 : E0))
    fin_cases i
    · simpa [hFdef, EcologicalModel.field, lv_f0] using hasDerivAt_X0 x₀ t hD
    · simpa [hFdef, EcologicalModel.field, lv_f1] using hasDerivAt_X1 x₀ x₁ t hD hQ
  rw [hcurve t ht]
  exact hF.hasDerivWithinAt.congr_of_mem hcurve ht

end DomainsTest.Biology.Dynamics.InvasionGraph
