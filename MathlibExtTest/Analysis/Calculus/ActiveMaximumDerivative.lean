/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.ActiveMaximumDerivative
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Add

open Filter Set Asymptotics ActiveMaximumDerivative
open scoped Topology

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Lebl II 8.3.14: from differentiability and the shared derivative, recover both conclusions.
example {n : ℕ} {U : Set (Space n)} {p : Space n} {f g h : Space n → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p)
    (he : fderiv ℝ f p = fderiv ℝ h p) (hfg : f p = g p) (hgh : g p = h p)
    (hb : ∀ x ∈ U, f x ≤ g x ∧ g x ≤ h x) :
    DifferentiableAt ℝ g p ∧ fderiv ℝ g p = fderiv ℝ f p := by
  have hh' : HasFDerivAt h (fderiv ℝ f p) p := he.symm ▸ hh.hasFDerivAt
  have hd := derivative_between hf.hasFDerivAt.hasFDerivWithinAt hh'.hasFDerivWithinAt
    hfg hgh.symm (mem_of_superset (self_mem_nhdsWithin : U ∈ 𝓝[U] p) hb)
  have hg := hd.hasFDerivAt (hU.mem_nhds hp)
  exact ⟨hg.differentiableAt, hg.fderiv⟩

private def f (i : Fin 2) (x : ℝ) := if i = 0 then x else -x

private noncomputable def L (i : Fin 2) : ℝ →L[ℝ] ℝ :=
  if i = 0 then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ

private theorem hd (i : Fin 2) (x : ℝ) : HasFDerivAt (f i) (L i) x := by
  by_cases h : i = 0
  · rw [show f i = id by funext y; simp [f, h]]; simpa [L, h] using hasFDerivAt_id (𝕜 := ℝ) x
  · rw [show f i = -id by funext y; simp [f, h]]
    simpa [L, h] using (hasFDerivAt_id (𝕜 := ℝ) x).neg

private theorem maximum_abs (x : ℝ) : Finset.univ.sup' Finset.univ_nonempty (fun i => f i x) =
    |x| := by
  change ({0, 1} : Finset (Fin 2)).sup' (by decide) _ = _
  rw [Finset.sup'_insert (Finset.singleton_nonempty 1), Finset.sup'_singleton]
  simp [f, abs_eq_max_neg]

-- Both branches are active at zero, so the first-order model itself is the absolute value.
example : ∃ H : ℝ → ℝ, (∀ v, H v = |v|) ∧ (fun x => |x| - H x) =o[𝓝 0] (fun x : ℝ => x) := by
  obtain ⟨H, hm, he⟩ := maximum_expansion (fun i => hd i 0)
  refine ⟨H, fun v => ?_, by simpa only [maximum_abs, abs_zero, sub_zero] using he⟩
  have h := hm v
  have active (i : Fin 2) : f i 0 = Finset.univ.sup' Finset.univ_nonempty (fun j => f j 0) := by
    simp [f]
  have h0 : L 0 v ≤ H v := h.2 ⟨0, active 0, rfl⟩
  have h1 : L 1 v ≤ H v := h.2 ⟨1, active 1, rfl⟩
  have hvpos : v ≤ H v := by simpa [L] using h0
  have hvneg : -v ≤ H v := by simpa [L] using h1
  apply le_antisymm _ (by rw [abs_eq_max_neg]; exact max_le hvpos hvneg)
  obtain ⟨i, _, hi⟩ := h.1
  rw [← hi]; by_cases h : i = 0 <;> simp [L, h, le_abs_self, neg_le_abs]

-- A tie with opposite derivatives precludes differentiability; away from it the lower branch
-- does not constrain the derivative.
example : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  intro h
  have hD := h.hasFDerivAt
  simp_rw [← maximum_abs] at hD
  have ha := (maximum_hasFDerivAt_iff (fun i => hd i 0) _).mp hD
  have h0 := ha 0 (by simp [f])
  have h1 := ha 1 (by simp [f])
  have he := congrArg (fun K : ℝ →L[ℝ] ℝ => K 1) (h0.trans h1.symm)
  norm_num [L] at he

example : HasFDerivAt (fun x : ℝ => |x|) (ContinuousLinearMap.id ℝ ℝ) 1 := by
  simp_rw [← maximum_abs]
  apply (maximum_hasFDerivAt_iff (fun i => hd i 1) _).mpr
  intro i hi; by_cases h : i = 0
  · simp [L, h]
  · change f i 1 = Finset.univ.sup' Finset.univ_nonempty (fun j => f j 1) at hi
    rw [maximum_abs] at hi
    norm_num [f, h] at hi
