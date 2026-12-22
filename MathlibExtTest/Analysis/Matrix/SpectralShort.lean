/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SpectralShort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Matrix.SpectralShort Module.End
open scoped ComplexOrder

namespace SpectralShortExamples

private abbrev E := EuclideanSpace ℂ (Fin 2)
private def v (i : Fin 2) : ℝ := if i = 0 then 1 else 4
private noncomputable def A := Matrix.diagonal fun i : Fin 2 ↦ (v i : ℂ)
private def S : Submodule ℂ E where
  carrier := {x | x 0 = x 1}
  zero_mem' := rfl
  add_mem' := fun hx hy ↦ congrArg₂ (· + ·) hx hy
  smul_mem' := fun c _ hx ↦ congrArg (c * ·) hx

private lemma act (x : E) (i : Fin 2) : A.toEuclideanLin x i = (v i : ℂ) * x i := by
  change (diagonal (fun k : Fin 2 ↦ (v k : ℂ)) *ᵥ x.ofLp) i = _
  simp [mulVec, dotProduct, diagonal_apply]

private lemma low : upperSpectralSubspace A 1 = ⊤ := by
  apply top_unique
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  rw [← b.toBasis.span_eq]; apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h : 1 ≤ v i := by simp [v]; split <;> norm_num
  apply (le_iSup_of_le (v i) (le_iSup (fun _ : 1 ≤ v i ↦
    eigenspace A.toEuclideanLin ((v i : ℝ) : ℂ)) h) : _ ≤ upperSpectralSubspace A 1)
  rw [mem_eigenspace_iff]; ext k
  simp only [act, b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split <;> simp_all

private lemma above_one (t : ℝ) (ht : 1 < t) : S ⊓ upperSpectralSubspace A t = ⊥ := by
  let N : Submodule ℂ E := (PiLp.projₗ 2 (fun _ : Fin 2 ↦ ℂ) (𝕜 := ℂ) 0).ker
  have hN : upperSpectralSubspace A t ≤ N := by
    apply iSup_le; intro r; apply iSup_le; intro hr x hx
    rw [mem_eigenspace_iff] at hx
    have eq := congrArg (fun y : E ↦ y 0) hx
    change A.toEuclideanLin x 0 = (r : ℂ) * x 0 at eq
    rw [act, show v 0 = 1 by simp [v], Complex.ofReal_one, one_mul] at eq
    change x 0 = 0
    have hmul : ((r : ℂ) - 1) * x 0 = 0 := by rw [sub_mul, one_mul, ← eq, sub_self]
    apply (mul_eq_zero.mp hmul).resolve_left
    exact sub_ne_zero.mpr (by exact_mod_cast (ht.trans_le hr).ne')
  apply le_antisymm _ bot_le; rintro x ⟨hs, hu⟩
  change x = 0
  have hx : x 0 = 0 := hN hu
  change x 0 = x 1 at hs
  ext i; fin_cases i <;> simp_all

-- For diag(1,4) and the oblique line x₀ = x₁, the spectral short retains level 1 on
-- that line, but none of the higher levels. In particular this is not the compression.
example : ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
    @IsGreatest _ ⟨OlsonLE⟩ {C | C.PosSemidef ∧ OlsonLE C A ∧ C.toEuclideanLin.range ≤ S} B ∧
    upperSpectralSubspace B 1 = S ∧ ∀ t > 1, upperSpectralSubspace B t = ⊥ := by
  have hA : A.PosSemidef := by
    apply Matrix.PosSemidef.diagonal; intro i
    change (0 : ℂ) ≤ (v i : ℂ)
    exact_mod_cast (show 0 ≤ v i by unfold v; split <;> norm_num)
  obtain ⟨B, hB, hc⟩ := exists_spectral_short A hA S
  refine ⟨B, hB, ?_, fun t ht ↦ (hc t (zero_lt_one.trans ht)).trans (above_one t ht)⟩
  rw [hc 1 zero_lt_one, low, inf_top_eq]

end SpectralShortExamples
