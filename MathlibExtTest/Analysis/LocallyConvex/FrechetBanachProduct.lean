/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Basic
import MathlibExt.Analysis.LocallyConvex.FrechetBanachProduct

/-! # Checks for the completed-seminorm representation -/

open FrechetBanachProduct Set Topology

noncomputable section

-- The zero seminorm is permitted and its factor really is trivial.
example : Subsingleton (Factor (0 : Seminorm ℝ ℝ)) := by
  let p : Seminorm ℝ ℝ := 0
  have hz (x : ℝ) : coordinate p x = 0 := norm_eq_zero.mp (by simp [p])
  have hall (z : Factor p) : z = 0 :=
    isClosed_property (denseRange_coordinate p) (isClosed_eq continuous_id continuous_const) hz z
  exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩

-- Repeating the usual complex norm gives dense coordinate images, but not the full product:
-- this tuple has zeroth coordinate zero and first coordinate the image of one.
private abbrev p : ℕ → Seminorm ℂ ℂ := fun _ ↦ normSeminorm ℂ ℂ

private theorem hp : WithSeminorms p := by
  apply (SeminormFamily.withSeminorms_iff_nhds_eq_iInf p).mpr
  simpa only [p, coe_normSeminorm, iInf_const] using (comap_norm_nhds_zero (E := ℂ)).symm

-- The homeomorphism's underlying tuple simplifies without unfolding its construction.
example (x : ℂ) : (equivRange hp x : (n : ℕ) → Factor (p n)) = diagonal p x := by simp

private def spike (n : ℕ) : Factor (p n) :=
  if n = 1 then coordinate (p n) 1 else 0

example : spike ∉ LinearMap.range (diagonal p) := by
  intro h
  have hm : Monotone p := fun _ _ _ ↦ le_rfl
  have he := (mem_range_iff_compatible hp hm spike).mp h 0
  have hzero : coordinate (p 0) 1 = 0 := by simpa [spike] using he
  have := congrArg norm hzero
  simp [p] at this

-- Complex scalar multiplication survives the quotient and completion, even though
-- local convexity in the characterization is stated over the underlying real field.
example (x : ℂ) : (diagonal p (Complex.I • x)) 2 = Complex.I • coordinate (p 2) x :=
  (coordinate (p 2)).map_smul _ _

-- No norm on the product is needed, even at complex scalars: the forward implication
-- applies directly to all complex sequences, not just to bounded ones.
example : ∃ (B : ℕ → Type) (g : ∀ n, NormedAddCommGroup (B n)), letI := g
    ∃ (v : ∀ n, NormedSpace ℂ (B n)), letI := v
      (∀ n, CompleteSpace (B n)) ∧ ∃ S : Submodule ℂ ((n : ℕ) → B n),
        IsClosed (S : Set ((n : ℕ) → B n)) ∧ Nonempty ((ℕ → ℂ) ≃L[ℂ] S) :=
  (frechet_iff_closed_subspace_banach_product ℂ (ℕ → ℂ)).mp
    ⟨inferInstance, inferInstance, inferInstance⟩

-- The reverse implication works on a genuine infinite product in the product topology.
example (S : Submodule ℝ (ℕ → ℝ)) (hS : IsClosed (S : Set (ℕ → ℝ))) :
    TopologicalSpace.MetrizableSpace S ∧ LocallyConvexSpace ℝ S ∧ CompleteSpace S := by
  let e : S ≃L[ℝ] S := ContinuousLinearEquiv.refl ℝ S
  have : IsUniformAddGroup S := IsUniformAddGroup.comap S.subtype.toAddMonoidHom
  apply (frechet_iff_closed_subspace_banach_product ℝ S).mpr
  exact ⟨fun _ ↦ ℝ, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, S, hS, ⟨e⟩⟩
