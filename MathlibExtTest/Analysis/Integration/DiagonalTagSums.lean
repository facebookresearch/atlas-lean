/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DiagonalTagSums
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.NormNum

open Set MeasureTheory BoxIntegral Filter MathlibExt.Analysis.Integration DiagonalTagSums

-- Lebl II, Exercise 10.1.11(a): the actual tagged integral on the unit square, not merely a
-- limit taken along a particular sequence of matching grids.
example : let Q := Box.mk (0 : Fin 2 → ℝ) 1 (fun _ => zero_lt_one)
    HasIntegral Q IntegrationParams.Riemann
      (fun x => if x 0 = x 1 then (1 : ℝ) else 0) BoxAdditiveMap.volume 0 := by
  intro Q
  let f (x : Fin 2 → ℝ) : ℝ := if x 0 = x 1 then 1 else 0
  let proj (i : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let L := proj 0 - proj 1
  have ht : L.ker ≠ ⊤ := by
    intro h
    have hh : (fun i : Fin 2 => (i.val : ℝ)) ∈ L.ker := h ▸ Submodule.mem_top
    change ((0 : Fin 2).val : ℝ) - ((1 : Fin 2).val : ℝ) = 0 at hh; norm_num at hh
  have hn : ∀ᵐ x : Fin 2 → ℝ, x 0 ≠ x 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (volume.addHaar_submodule L.ker ht)] with x hx
    intro he; apply hx; change x 0 - x 1 = 0; exact sub_eq_zero.mpr he
  have hc : ∀ᵐ x ∂volume, ContinuousAt f x := by
    filter_upwards [hn] with x hx
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    have ho : IsOpen {x : Fin 2 → ℝ | x 0 ≠ x 1} :=
      isOpen_ne_fun (continuous_apply 0) (continuous_apply 1)
    filter_upwards [ho.mem_nhds hx] with y hy using ite_eq_right hy
  have H := AEContinuous.hasBoxIntegral (I := Q) (f := f) volume
    ⟨1, fun x _ => by dsimp [f]; split <;> simp⟩ hc IntegrationParams.Riemann
  have he : f =ᵐ[volume.restrict (Q : Set (Fin 2 → ℝ))] 0 := ae_restrict_of_ae (hn.mono
    (fun x hx => ite_eq_right hx))
  change HasIntegral Q IntegrationParams.Riemann f BoxAdditiveMap.volume 0
  rw [integral_congr_ae he] at H
  simp only [Pi.zero_apply, MeasureTheory.integral_zero] at H
  exact H

-- An adjacent cell can contribute even though its interior misses the diagonal.
-- Pick just that cell; extracting the realized subset again certifies the upper band constraint.
example {a b : ℝ} (P : Partition a b) (i j : Fin P.n) (hij : i.val + 1 = j.val) :
    let w (i : Fin P.n) := P.points i.succ - P.points i.castSucc
    w i * w j ∈ values P ∧
      ∃ A : Finset (Fin P.n × Fin P.n),
        (∀ p ∈ A, p.1.val ≤ p.2.val + 1 ∧ p.2.val ≤ p.1.val + 1) ∧
        ∑ p ∈ A, w p.1 * w p.2 = w i * w j := by
  intro w
  have hv : w i * w j ∈ values P := by
    apply (mem_values_iff P _).mpr
    refine ⟨{(i, j)}, ?_, by simp [w]⟩
    intro p hp; obtain rfl := Finset.mem_singleton.mp hp; dsimp only; omega
  exact ⟨hv, (mem_values_iff P _).mp hv⟩

private noncomputable def four : Partition 0 1 where
  n := 4
  points i := (i.val : ℝ) / 4
  ordered := fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)
  first := by norm_num
  last := by norm_num

private theorem four_width (i : Fin four.n) :
    four.points i.succ - four.points i.castSucc = 1 / 4 := by
  change ((i.val + 1 : ℕ) : ℝ) / 4 - (i.val : ℝ) / 4 = 1 / 4; push_cast; ring

-- The four-by-four unit grid realizes precisely the eleven values 0, 1/16, ..., 10/16.
example (v : ℝ) : v ∈ values four ↔ ∃ k : ℕ, k ≤ 10 ∧ v = k / 16 := by
  rw [uniform_spectrum four four_width]; change (∃ k : ℕ, k ≤ 10 ∧ _) ↔ _
  constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, by ring⟩

example {a b : ℝ} (P : Partition a b) {v : ℝ} (hv : v ∈ values P) (h : ℝ)
    (hh : P.mesh ≤ h) : v ≤ 3 * h * (b - a) := by
  apply (mesh_bound P hv).2.trans
  exact mul_le_mul_of_nonneg_right (by linarith : 3 * P.mesh ≤ 3 * h) (sub_nonneg.mpr P.a_le_b)
