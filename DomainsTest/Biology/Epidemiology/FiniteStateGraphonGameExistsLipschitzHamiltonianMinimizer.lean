/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FiniteStateGraphonGameExistsLipschitzHamiltonianMinimizer
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the Lipschitz Hamiltonian minimizer

A concrete two-state model with control set `[0, 1]`, control-affine rates `q = a * z` and
running cost `a ^ 2 + t * a + z * a`, whose Hamiltonian minimizer is the clamped vertex of a
quadratic. Applying `exists_lipschitz_hamiltonianMinimizer` yields Lipschitz bounds for the
minimizer in time, in the aggregate and in the value function separately.
-/

open Set Matrix
open Domains.Biology.Epidemiology.FiniteStateGraphonGame
open Domains.Biology.Epidemiology.FiniteStateGraphonGameExistsLipschitzHamiltonianMinimizer

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.FiniteStateGraphonGameExistsLipschitzHamiltonianMinimizer

/-- A concrete two-state test model with `T = 1`, `A = [0, 1]`, rates `q = a * z` and running
cost `a ^ 2 + t * a + z * a`. -/
private def testModel : Model (Fin 2) :=
  { T := 1
    A := Icc 0 1
    w := fun _ _ => 0
    q := fun _ _ _ a z => a * z
    K := fun _ _ => 0
    f := fun _ t _ z a => a ^ 2 + t * a + z * a
    g := fun _ _ _ => 0
    p₀ := fun _ _ => 0 }

/-- The `Q₁` part (zero) of the test model's rates. -/
private def testQ₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0

/-- The `Q₂` part of the test model's rates. -/
private def testQ₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun z => Matrix.of fun _ _ => z

/-- The clamped vertex minimizing the test Hamiltonian: with `S = ∑ h` and `K = z * S + t + z`,
`H(a) = a ^ 2 + K * a` is minimized over `[0, 1]` at the clamp of `-K / 2`. -/
private noncomputable def testMinimizer (_x t : ℝ) (_e : Fin 2) (z : ℝ) (h : Fin 2 → ℝ) : ℝ :=
  max 0 (min 1 (-(z * (∑ e', h e') + t + z) / 2))

/-- The test control set is `[0, 1]`. -/
private theorem testModel_A : testModel.A = Icc (0 : ℝ) 1 := rfl

/-- The test rates are control-affine. -/
private theorem testModel_rates : ∀ (x a : ℝ), a ∈ testModel.A → ∀ z,
    testModel.rateMatrix x a z = testQ₁ z + a • testQ₂ z := by
  intro x a _ z
  change Matrix.of (fun _ _ : Fin 2 => a * z) = testQ₁ z + a • testQ₂ z
  rw [← Matrix.ext_iff]
  intro e e'
  change a * z = (testQ₁ z + a • testQ₂ z) e e'
  simp [testQ₁, testQ₂]

/-- The test `Q₂` has locally Lipschitz entries (they are the identity). -/
private theorem testModel_lipschitz :
    ∀ e e', LocallyLipschitz fun z => testQ₂ z e e' := fun _ _ => LocallyLipschitz.id

/-- The test running cost is `C¹` in the control. -/
private theorem testModel_contDiff (t : ℝ) (_e : Fin 2) (z : ℝ) :
    ContDiff ℝ 1 (testModel.f 0 t _e z) := by
  change ContDiff ℝ 1 (fun a : ℝ => a ^ 2 + t * a + z * a)
  have c1 : ContDiff ℝ 1 (fun a : ℝ => a ^ 2) := contDiff_id.pow 2
  have c2 : ContDiff ℝ 1 (fun a : ℝ => t * a) := ContDiff.const_smul t contDiff_id
  have c3 : ContDiff ℝ 1 (fun a : ℝ => z * a) := ContDiff.const_smul z contDiff_id
  exact (c1.add c2).add c3

/-- The test running cost is `2`-strongly convex in the control. -/
private theorem testModel_convex (t : ℝ) (_e : Fin 2) (z : ℝ) :
    StrongConvexOn testModel.A 2 (testModel.f 0 t _e z) := by
  rw [testModel_A]
  change StrongConvexOn (Icc (0 : ℝ) 1) 2 (fun a : ℝ => a ^ 2 + t * a + z * a)
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : ℝ => (x ^ 2 + t * x + z * x) - 2 / 2 * ‖x‖ ^ 2)
      = (fun x : ℝ => t * x + z * x) := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b _ _ _
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

/-- The derivative of the test running cost is `1`-Lipschitz in `(t, z)`. -/
private theorem testModel_deriv (R : ℝ) :
    ∃ C : ℝ, ∀ e, ∀ a ∈ testModel.A, ∀ t t' z z', |t| ≤ R → |t'| ≤ R → |z| ≤ R →
      |z'| ≤ R → |deriv (testModel.f 0 t e z) a - deriv (testModel.f 0 t' e z') a|
        ≤ C * (|t - t'| + |z - z'|) := by
  refine ⟨1, fun e a _ t t' z z' _ _ _ _ => ?_⟩
  have hder : ∀ (t z a : ℝ), deriv (testModel.f 0 t e z) a = 2 * a + t + z := by
    intro t z a
    change deriv (fun a : ℝ => a ^ 2 + t * a + z * a) a = 2 * a + t + z
    have d1 : DifferentiableAt ℝ (fun a : ℝ => a ^ 2) a := by fun_prop
    have d2 : DifferentiableAt ℝ (fun a : ℝ => t * a) a := by fun_prop
    have d3 : DifferentiableAt ℝ (fun a : ℝ => z * a) a := by fun_prop
    have e1 : deriv (fun a : ℝ => a ^ 2) a = 2 * a := by simp
    have e2 : deriv (fun a : ℝ => t * a) a = t := by simp
    have e3 : deriv (fun a : ℝ => z * a) a = z := by simp
    change deriv ((fun a : ℝ => a ^ 2) + (fun a : ℝ => t * a) + (fun a : ℝ => z * a)) a
      = 2 * a + t + z
    rw [deriv_add (d1.add d2) d3, deriv_add d1 d2, e1, e2, e3]
  rw [hder t z a, hder t' z' a, one_mul]
  calc |(2 * a + t + z) - (2 * a + t' + z')| = |(t - t') + (z - z')| := by congr 1; ring
    _ ≤ |t - t'| + |z - z'| := abs_add_le _ _

/-- The clamped vertex is a Hamiltonian minimizer for the test model: the Hamiltonian is a
quadratic in the control, minimized over `[0, 1]` at the clamped vertex. -/
private theorem testModel_minimizer : testModel.IsHamiltonianMinimizer testMinimizer := by
  intro _x t _e z h
  constructor
  · rw [testModel_A]
    change max 0 (min 1 (-(z * (∑ e', h e') + t + z) / 2)) ∈ Icc (0 : ℝ) 1
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro a ha
    have hH : ∀ b ∈ testModel.A, testModel.hamiltonian _x t _e z h b
        = b ^ 2 + (z * (∑ e', h e') + t + z) * b := by
      intro b hb
      have hQb := testModel_rates _x b hb z
      simp only [Model.hamiltonian, hQb, Matrix.add_mulVec, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : ((testQ₁ z) *ᵥ h) _e = 0 := by simp [testQ₁]
      have h1 : ((testQ₂ z) *ᵥ h) _e = z * ∑ e', h e' := by
        change (∑ i, z * h i) = z * ∑ e', h e'
        rw [Finset.mul_sum]
      rw [h0, h1]
      change (0 : ℝ) + b * (z * ∑ e', h e') + (b ^ 2 + t * b + z * b)
        = b ^ 2 + (z * (∑ e', h e') + t + z) * b
      ring
    have hm : testMinimizer _x t _e z h ∈ testModel.A := by
      rw [testModel_A]
      change max 0 (min 1 (-(z * (∑ e', h e') + t + z) / 2)) ∈ Icc (0 : ℝ) 1
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [hH _ hm, hH _ ha]
    have haI : a ∈ Icc (0 : ℝ) 1 := by
      rw [← testModel_A]
      exact ha
    set K : ℝ := z * (∑ e', h e') + t + z with hK
    set v : ℝ := -K / 2 with hv
    have hKv : K = -2 * v := by rw [hv]; ring
    have hdiff : ∀ b c : ℝ, (b ^ 2 + K * b) - (c ^ 2 + K * c) = (b - c) * (b + c + K) := by
      intro b c
      ring
    have hmv : testMinimizer _x t _e z h = max 0 (min 1 v) := rfl
    rcases lt_or_ge v 0 with hv0 | hv0
    · rw [hmv, min_eq_right (by linarith : v ≤ 1), max_eq_left (le_of_lt hv0)]
      have h := hdiff 0 a
      have h2 : (0 : ℝ) ≤ 0 + a + K := by
        rw [hKv]
        linarith [haI.1, hv0]
      have hnonpos : (0 - a) * (0 + a + K) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [haI.1]) h2
      linarith [h, hnonpos]
    · rcases lt_or_ge 1 v with hv1 | hv1
      · rw [hmv, min_eq_left (le_of_lt hv1), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        have h := hdiff 1 a
        have h2 : 1 + a + K ≤ (0 : ℝ) := by
          rw [hKv]
          linarith [haI.2, hv1]
        have hnonpos : (1 - a) * (1 + a + K) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [haI.2]) h2
        linarith [h, hnonpos]
      · rw [hmv, min_eq_right hv1, max_eq_right hv0, hKv]
        have h := hdiff v a
        rw [hKv] at h
        have hsq : (v - a) * (v + a + -2 * v) = -((v - a) ^ 2) := by ring
        rw [hsq] at h
        have hnonpos : (v ^ 2 + -2 * v * v) - (a ^ 2 + -2 * v * a) ≤ 0 := by
          rw [h]
          exact neg_nonpos.mpr (sq_nonneg _)
        linarith [h, hnonpos]

/-- The main theorem applied to the concrete two-state model. -/
private theorem concrete_lipschitz :
    ∃ L : ℝ, ∀ e, ∀ t ∈ Icc 0 testModel.T, ∀ t' ∈ Icc 0 testModel.T,
      ∀ z ∈ Icc (-1) 1, ∀ z' ∈ Icc (-1) 1, ∀ h h' : Fin 2 → ℝ,
        (∀ e', |h e'| ≤ 1) → (∀ e', |h' e'| ≤ 1) →
          |testMinimizer 0 t e z h - testMinimizer 0 t' e z' h'|
            ≤ L * (|t - t'| + |z - z'| + ∑ e', |h e' - h' e'|) :=
  exists_lipschitz_hamiltonianMinimizer testModel testModel_A 0
    (fun a ha z => testModel_rates 0 a ha z)
    testModel_lipschitz testModel_contDiff (show (0 : ℝ) < 2 by norm_num)
    testModel_convex testModel_deriv testModel_minimizer 1 1

/-- The concrete minimizer attains `0`: at the origin it is the left endpoint. -/
example : testMinimizer 0 0 0 0 (fun _ => 0) = 0 := by
  simp [testMinimizer]

/-- The concrete minimizer attains `1`: far below the vertex it is the right endpoint. -/
example : testMinimizer 0 (-1) 0 (-1) (fun _ => 1) = 1 := by
  simp [testMinimizer]
  norm_num

/-- The concrete minimizer is Lipschitz in time alone. -/
example : ∃ L : ℝ, ∀ t t' : ℝ, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → ∀ z : ℝ,
    ∀ h : Fin 2 → ℝ, |z| ≤ 1 → (∀ e', |h e'| ≤ 1) →
      |testMinimizer 0 t 0 z h - testMinimizer 0 t' 0 z h| ≤ L * |t - t'| := by
  obtain ⟨L, hL⟩ := concrete_lipschitz
  refine ⟨L, fun t t' ht ht' z h hz hh => ?_⟩
  have hz' : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp hz
  have htT : t ∈ Icc 0 testModel.T := ht
  have ht'T : t' ∈ Icc 0 testModel.T := ht'
  have h := hL 0 t htT t' ht'T z hz' z hz' h h hh hh
  simpa using h

/-- The concrete minimizer is Lipschitz in the aggregate alone. -/
example : ∃ L : ℝ, ∀ z z' : ℝ, z ∈ Icc (-1 : ℝ) 1 → z' ∈ Icc (-1 : ℝ) 1 → ∀ t : ℝ,
    ∀ h : Fin 2 → ℝ, t ∈ Icc (0 : ℝ) 1 → (∀ e', |h e'| ≤ 1) →
      |testMinimizer 0 t 0 z h - testMinimizer 0 t 0 z' h| ≤ L * |z - z'| := by
  obtain ⟨L, hL⟩ := concrete_lipschitz
  refine ⟨L, fun z z' hz hz' t h ht hh => ?_⟩
  have htT : t ∈ Icc 0 testModel.T := ht
  have h := hL 0 t htT t htT z hz z' hz' h h hh hh
  simpa using h

/-- The concrete minimizer is Lipschitz in the value function alone. -/
example : ∃ L : ℝ, ∀ h h' : Fin 2 → ℝ, (∀ e', |h e'| ≤ 1) → (∀ e', |h' e'| ≤ 1) →
    ∀ t : ℝ, ∀ z : ℝ, t ∈ Icc (0 : ℝ) 1 → |z| ≤ 1 →
      |testMinimizer 0 t 0 z h - testMinimizer 0 t 0 z h'| ≤ L * ∑ e', |h e' - h' e'| := by
  obtain ⟨L, hL⟩ := concrete_lipschitz
  refine ⟨L, fun h h' hh hh' t z ht hz => ?_⟩
  have htT : t ∈ Icc 0 testModel.T := ht
  have hz' : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp hz
  have h := hL 0 t htT t htT z hz' z hz' h h' hh hh'
  simpa using h

end DomainsTest.Biology.Epidemiology.FiniteStateGraphonGameExistsLipschitzHamiltonianMinimizer
