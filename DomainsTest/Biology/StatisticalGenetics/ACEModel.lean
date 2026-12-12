/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ACEModel

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the ACE variance-component model

Witnesses of `IsACEModel` for a monozygotic and for a dizygotic pair, built from independent
standard normal coordinates, and the moments and the identification evaluated on them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Domains.Biology.StatisticalGenetics.ACEModel

namespace DomainsTest.Biology.StatisticalGenetics.ACEModel

/-! ### Independent standard normal coordinates -/

/-- `n` independent standard normal coordinates. -/
noncomputable abbrev stdNormal (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

lemma hasLaw_eval {n : ℕ} (i : Fin n) :
    HasLaw (fun ω : Fin n → ℝ => ω i) (gaussianReal 0 1) (stdNormal n) :=
  (measurePreserving_eval (fun _ => gaussianReal 0 1) i).hasLaw

lemma iIndepFun_eval (n : ℕ) : iIndepFun (fun i (ω : Fin n → ℝ) => ω i) (stdNormal n) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

lemma variance_eval {n : ℕ} (i : Fin n) : Var[fun ω : Fin n → ℝ => ω i; stdNormal n] = 1 := by
  rw [(hasLaw_eval i).variance_eq, variance_id_gaussianReal, NNReal.coe_one]

/-! ### Non-vacuity: a monozygotic pair -/

/-- Non-vacuity for monozygotic twins: on four independent standard normal coordinates, the
twins share the genetic value `A₁ = A₂ = ω 0`, and `C = ω 1`, `E₁ = ω 2`, `E₂ = ω 3`. -/
theorem isACEModel_mz (a c e : ℝ) :
    IsACEModel (stdNormal 4) 1 a c e (fun ω => ω 0) (fun ω => ω 0) (fun ω => ω 1)
      (fun ω => ω 2) (fun ω => ω 3) (fun ω => a * ω 0 + c * ω 1 + e * ω 2)
      (fun ω => a * ω 0 + c * ω 1 + e * ω 3) where
  isProbabilityMeasure := inferInstance
  hasLaw_A₁ := hasLaw_eval 0
  hasLaw_A₂ := hasLaw_eval 0
  hasLaw_C := hasLaw_eval 1
  hasLaw_E₁ := hasLaw_eval 2
  hasLaw_E₂ := hasLaw_eval 3
  covariance_A := by
    rw [covariance_self (measurable_pi_apply 0).aemeasurable, variance_eval]
  indepFun_A := by
    have h := (iIndepFun_eval 4).indepFun_finset {0} {1, 2, 3} (by decide)
      fun i => measurable_pi_apply i
    have hφ : Measurable fun f : ({0} : Finset (Fin 4)) → ℝ =>
        (f ⟨0, by simp⟩, f ⟨0, by simp⟩) := by fun_prop
    have hψ : Measurable fun g : ({1, 2, 3} : Finset (Fin 4)) → ℝ =>
        (g ⟨1, by simp⟩, g ⟨2, by simp⟩, g ⟨3, by simp⟩) := by fun_prop
    exact h.comp hφ hψ
  indepFun_C := by
    have h := (iIndepFun_eval 4).indepFun_finset {1} {2, 3} (by decide)
      fun i => measurable_pi_apply i
    have hφ : Measurable fun f : ({1} : Finset (Fin 4)) → ℝ => f ⟨1, by simp⟩ := by fun_prop
    have hψ : Measurable fun g : ({2, 3} : Finset (Fin 4)) → ℝ =>
        (g ⟨2, by simp⟩, g ⟨3, by simp⟩) := by fun_prop
    exact h.comp hφ hψ
  indepFun_E := (iIndepFun_eval 4).indepFun (by decide : (2 : Fin 4) ≠ 3)
  y₁_eq _ := rfl
  y₂_eq _ := rfl

/-! ### Non-vacuity: a dizygotic pair -/

/-- The second genetic value of the dizygotic witness, `ω 0 / 2 + (√3 / 2) ω 4`. -/
noncomputable def dzA₂ (ω : Fin 5 → ℝ) : ℝ := 1 / 2 * ω 0 + Real.sqrt 3 / 2 * ω 4

lemma hasLaw_dzA₂ : HasLaw dzA₂ (gaussianReal 0 1) (stdNormal 5) := by
  have hmul (k : ℝ) (i : Fin 5) : HasLaw (fun ω : Fin 5 → ℝ => k * ω i)
      (gaussianReal (k * 0) (.mk (k ^ 2) (sq_nonneg _) * 1)) (stdNormal 5) :=
    HasLaw.fun_comp (Y := fun y : ℝ => k * y) ⟨by fun_prop, gaussianReal_map_const_mul k⟩
      (hasLaw_eval i)
  have hind : IndepFun (fun ω : Fin 5 → ℝ => 1 / 2 * ω 0) (fun ω => Real.sqrt 3 / 2 * ω 4)
      (stdNormal 5) :=
    ((iIndepFun_eval 5).indepFun (by decide : (0 : Fin 5) ≠ 4)).comp
      (φ := fun y : ℝ => 1 / 2 * y) (ψ := fun y : ℝ => Real.sqrt 3 / 2 * y) (by fun_prop)
      (by fun_prop)
  refine ⟨by unfold dzA₂; fun_prop, ?_⟩
  have h := gaussianReal_add_gaussianReal_of_indepFun hind (hmul _ 0) (hmul _ 4)
  have hfun : dzA₂ = (fun ω : Fin 5 → ℝ => 1 / 2 * ω 0) + fun ω => Real.sqrt 3 / 2 * ω 4 := rfl
  rw [hfun, h]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one, mul_one,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num

/-- Non-vacuity for dizygotic twins or full siblings: on five independent standard normal
coordinates, `A₁ = ω 0` and `A₂ = ω 0 / 2 + (√3 / 2) ω 4`, which are standard normal with
covariance `1/2`, and `C = ω 1`, `E₁ = ω 2`, `E₂ = ω 3`. -/
theorem isACEModel_dz (a c e : ℝ) :
    IsACEModel (stdNormal 5) (1 / 2) a c e (fun ω => ω 0) dzA₂ (fun ω => ω 1) (fun ω => ω 2)
      (fun ω => ω 3) (fun ω => a * ω 0 + c * ω 1 + e * ω 2)
      (fun ω => a * dzA₂ ω + c * ω 1 + e * ω 3) where
  isProbabilityMeasure := inferInstance
  hasLaw_A₁ := hasLaw_eval 0
  hasLaw_A₂ := hasLaw_dzA₂
  hasLaw_C := hasLaw_eval 1
  hasLaw_E₁ := hasLaw_eval 2
  hasLaw_E₂ := hasLaw_eval 3
  covariance_A := by
    have h0 : MemLp (fun ω : Fin 5 → ℝ => ω 0) 2 (stdNormal 5) :=
      (hasLaw_eval 0).memLp (memLp_id_gaussianReal' 2 (by norm_num))
    have h4 : MemLp (fun ω : Fin 5 → ℝ => ω 4) 2 (stdNormal 5) :=
      (hasLaw_eval 4).memLp (memLp_id_gaussianReal' 2 (by norm_num))
    have hfun : dzA₂ = (fun ω : Fin 5 → ℝ => 1 / 2 * ω 0) + fun ω => Real.sqrt 3 / 2 * ω 4 := rfl
    rw [hfun, covariance_add_right h0 (h0.const_mul _) (h4.const_mul _),
      covariance_const_mul_right, covariance_const_mul_right,
      covariance_self (measurable_pi_apply 0).aemeasurable, variance_eval,
      ((iIndepFun_eval 5).indepFun (by decide : (0 : Fin 5) ≠ 4)).covariance_eq_zero h0 h4]
    ring
  indepFun_A := by
    have h := (iIndepFun_eval 5).indepFun_finset {0, 4} {1, 2, 3} (by decide)
      fun i => measurable_pi_apply i
    have hφ : Measurable fun f : ({0, 4} : Finset (Fin 5)) → ℝ =>
        (f ⟨0, by simp⟩, 1 / 2 * f ⟨0, by simp⟩ + Real.sqrt 3 / 2 * f ⟨4, by simp⟩) := by
      fun_prop
    have hψ : Measurable fun g : ({1, 2, 3} : Finset (Fin 5)) → ℝ =>
        (g ⟨1, by simp⟩, g ⟨2, by simp⟩, g ⟨3, by simp⟩) := by fun_prop
    exact h.comp hφ hψ
  indepFun_C := by
    have h := (iIndepFun_eval 5).indepFun_finset {1} {2, 3} (by decide)
      fun i => measurable_pi_apply i
    have hφ : Measurable fun f : ({1} : Finset (Fin 5)) → ℝ => f ⟨1, by simp⟩ := by fun_prop
    have hψ : Measurable fun g : ({2, 3} : Finset (Fin 5)) → ℝ =>
        (g ⟨2, by simp⟩, g ⟨3, by simp⟩) := by fun_prop
    exact h.comp hφ hψ
  indepFun_E := (iIndepFun_eval 5).indepFun (by decide : (2 : Fin 5) ≠ 3)
  y₁_eq _ := rfl
  y₂_eq _ := rfl

/-! ### The moments and the identification on the witnesses -/

/-- In the monozygotic witness, the phenotypes have variance `a² + c² + e²` and covariance
`a² + c²`. -/
example (a c e : ℝ) :
    Var[fun ω : Fin 4 → ℝ => a * ω 0 + c * ω 1 + e * ω 2; stdNormal 4] = a ^ 2 + c ^ 2 + e ^ 2 ∧
      cov[fun ω : Fin 4 → ℝ => a * ω 0 + c * ω 1 + e * ω 2,
        fun ω => a * ω 0 + c * ω 1 + e * ω 3; stdNormal 4] = a ^ 2 + c ^ 2 := by
  obtain ⟨-, -, -, h, -, hc, -⟩ := aceModel_variance_covariance (isACEModel_mz a c e)
  exact ⟨h, by rw [hc, one_mul]⟩

/-- With $a^2 = \frac12$ and $c^2 = e^2 = \frac14$, the witnesses have $r_{MZ} = \frac34$ and
$r_{DZ} = \frac12$, and the identification returns $a^2 = 2(r_{MZ} - r_{DZ}) = \frac12$,
$c^2 = 2 r_{DZ} - r_{MZ} = \frac14$ and $e^2 = 1 - r_{MZ} = \frac14$. -/
example :
    let a := Real.sqrt 2 / 2
    let y₁ := fun ω : Fin 4 → ℝ => a * ω 0 + 1 / 2 * ω 1 + 1 / 2 * ω 2
    let y₂ := fun ω : Fin 4 → ℝ => a * ω 0 + 1 / 2 * ω 1 + 1 / 2 * ω 3
    let y₁' := fun ω : Fin 5 → ℝ => a * ω 0 + 1 / 2 * ω 1 + 1 / 2 * ω 2
    let y₂' := fun ω : Fin 5 → ℝ => a * dzA₂ ω + 1 / 2 * ω 1 + 1 / 2 * ω 3
    cov[y₁, y₂; stdNormal 4] / Real.sqrt (Var[y₁; stdNormal 4] * Var[y₂; stdNormal 4]) = 3 / 4 ∧
      cov[y₁', y₂'; stdNormal 5] / Real.sqrt (Var[y₁'; stdNormal 5] * Var[y₂'; stdNormal 5]) =
        1 / 2 := by
  intro a y₁ y₂ y₁' y₂'
  have ha : a ^ 2 = 1 / 2 := by
    simp only [a, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h1 : a ^ 2 + (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 = 1 := by
    rw [ha]
    norm_num
  obtain ⟨hMZ, hDZ, hA, hC, hE, -⟩ :=
    aceModel_identification (isACEModel_mz a (1 / 2) (1 / 2)) (isACEModel_dz a (1 / 2) (1 / 2))
      h1
  refine ⟨?_, ?_⟩
  · rw [hMZ, ha]
    norm_num
  · rw [hDZ, ha]
    norm_num

end DomainsTest.Biology.StatisticalGenetics.ACEModel
