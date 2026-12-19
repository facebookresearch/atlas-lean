/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.ProperTrack
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Tests for movement of compact supports and joint properness -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology CompactPullback TopologicalSpace Set Topology
open scoped Polynomial
namespace ProperPullbackTest

private def translate : TopCat.of ℝ ⟶ TopCat.of ℝ := TopCat.ofHom (X := ℝ) (Y := ℝ)
  ⟨fun x => x + 1, continuous_id.add continuous_const⟩
private def slide : TopCat.Homotopy (𝟙 (TopCat.of ℝ)) translate where
  toFun p := p.2 + p.1.val
  continuous_toFun := continuous_snd.add (continuous_subtype_val.comp continuous_fst)
  map_zero_left := fun _ => add_zero _
  map_one_left := fun _ => rfl

-- The preimage of {1} moves from {1} to {0}. Over the whole translation homotopy it sweeps
-- exactly [0,1], not just the two endpoint preimages.
private lemma slide_proper (K : Compacts ℝ) : IsCompact (slide ⁻¹' (K : Set ℝ)) := by
  let m : unitInterval × (TopCat.of ℝ) → unitInterval × (TopCat.of ℝ) := fun p => (p.1, p.2-p.1.val)
  have hm : Continuous m := continuous_fst.prodMk (continuous_snd.sub
    (continuous_subtype_val.comp continuous_fst))
  have eq : slide ⁻¹' (K : Set ℝ) = m '' (univ ×ˢ (K : Set ℝ)) := by
    ext p; constructor
    · intro h; exact ⟨(p.1, slide p), ⟨trivial, h⟩, Prod.ext rfl (add_sub_cancel_right ..)⟩
    · rintro ⟨⟨t, y⟩, ⟨_, hy⟩, rfl⟩; change (y-t.val)+t.val ∈ K; simpa using hy
  rw [eq]; exact (isCompact_univ.prod K.isCompact).image hm

private def onePoint : Compacts ℝ := ⟨{(1:ℝ)}, isCompact_singleton⟩
example :
    (inverseImage (𝟙 (TopCat.of ℝ)) (start_preimage slide slide_proper) onePoint : Set ℝ) = {1} ∧
    (inverseImage translate (end_preimage slide slide_proper) onePoint : Set ℝ) = {0} ∧
    (track slide slide_proper onePoint : Set ℝ) = Icc (0:ℝ) 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · ext x; change x+1 = (1:ℝ) ↔ x = 0; constructor <;> intro h <;> linarith
  · ext x; rw [SetLike.mem_coe, mem_track]; constructor
    · rintro ⟨t, ht⟩; change x+t.val = 1 at ht; exact ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    · rintro ⟨h₀, h₁⟩; refine ⟨⟨1-x, by constructor <;> linarith⟩, ?_⟩
      change x + (1-x) = 1; ring

-- The shifted supports induce equal arrows in the colimit for ALL degrees and coefficients.
example (G : AddCommGrpCat.{0}) (n : ℕ) :
    pullAt G n translate onePoint (inverseImage translate (end_preimage slide slide_proper)
      onePoint) Subset.rfl ≫ colimit.ι (stages G n (TopCat.of ℝ)) _ =
        colimit.ι (stages G n (TopCat.of ℝ)) onePoint := by
  rw [← fromStage, ← pullback_homotopy G n slide slide_proper, pullback_id, Category.comp_id]

-- Every real polynomial x - t*x² here is proper, but its distant root at x=1/t escapes
-- to infinity as t tends to zero. There is no common compact bound even for K={0}.
private def bend : C(unitInterval × ℝ, ℝ) := ⟨fun p => p.2 - p.1.val * p.2^2, by fun_prop⟩
example : (∀ t : unitInterval, IsProperMap (fun x : ℝ => bend (t, x))) ∧
    ¬∃ L : Compacts ℝ, ∀ t : unitInterval, ∀ x : ℝ, bend (t, x) = 0 → x ∈ L := by
  constructor
  · intro t; let p : ℝ[X] := Polynomial.X - Polynomial.C t.val * Polynomial.X ^ 2
    have h : p.coeff 1 ≠ 0 := by simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
    have deg : 0 < p.degree := lt_of_lt_of_le (by norm_num : (0 : WithBot ℕ) < 1)
      (Polynomial.le_degree_of_ne_zero h)
    simpa [p, bend, Polynomial.eval_sub, Polynomial.eval_mul] using p.isProperMap_eval deg
  · rintro ⟨L, hL⟩; obtain ⟨b, hb⟩ := L.isCompact.bddAbove
    let x := max b 1 + 1
    have hx : 1 ≤ x := by dsimp [x]; linarith [le_max_right b (1:ℝ)]
    have hn : x ≠ 0 := by linarith
    let t : unitInterval := ⟨1/x, by
      constructor <;> first | positivity | exact (div_le_one (by linarith)).mpr hx⟩
    have hz : bend (t, x) = 0 := by change x - (1/x)*x^2 = 0; field_simp; ring
    have := hb (hL t x hz); dsimp [x] at this; linarith [le_max_left b (1:ℝ)]

end ProperPullbackTest
