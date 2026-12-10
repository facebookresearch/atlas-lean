/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTail
public import MathlibExt.CategoryTheory.Limits.AbFanElements

/-!
# The actual degreewise image of a later product tail

An element belongs to the image of the original later-tail degree map
exactly when all original coordinates below the new cutoff vanish. The
element in the later tail is supplied by the existing native product-fan
degree retraction. No chain-map retraction or preservation of homology is
asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HomologicalComplex₂

variable (K : HomologicalComplex₂ Ab.{u}ᵒᵖ (.down ℤ) (.down ℤ))
  [K.HasTotal (.down ℤ)]

/-- Vanishing of the original coordinates below s earns an actual
degreewise lift to the same later product tail. -/
theorem dualResolutionTailDegree_exists_lift_of_below_zero
    (p s n : ℤ) (hps : p ≤ s) (x : (K.dualResolutionTail p).X n)
    (hx : ∀ q r : ℤ, ∀ h : q + r = n, r < s →
      K.dualResolutionTailDegreeProjection p q r n h x = 0) :
    ∃ z : (K.dualResolutionTail s).X n,
      (K.dualResolutionTailMap p s hps).f n z = x := by
  let z := K.dualResolutionTailDegreeRetraction p s n x
  have hprojection (q r : ℤ) (h : q + r = n) (hr : s ≤ r) :
      K.dualResolutionTailDegreeRetraction p s n ≫
          K.dualResolutionTailDegreeProjection s q r n h =
        K.dualResolutionTailDegreeProjection p q r n h := by
    obtain ⟨m, rfl⟩ := Int.le.dest hr
    obtain rfl : q = n - (s + (m : ℤ)) := by omega
    exact K.dualResolutionTailDegreeRetraction_projection p s n m
  have hcoord (q r : ℤ) (h : q + r = n) :
      K.dualResolutionTailDegreeProjection p q r n h
          ((K.dualResolutionTailMap p s hps).f n z) =
        K.dualResolutionTailDegreeProjection p q r n h x := by
    have hn := ConcreteCategory.congr_hom
      (K.dualResolutionTailDegreeProjection_naturality p s q r n hps h) z
    change K.dualResolutionTailDegreeProjection p q r n h
        ((K.dualResolutionTailMap p s hps).f n z) =
      K.dualResolutionTailDegreeProjection s q r n h z at hn
    rw [hn]
    by_cases hr : s ≤ r
    · exact ConcreteCategory.congr_hom (hprojection q r h hr) x
    · rw [K.dualResolutionTailDegreeProjection_eq_zero s q r n h (by omega),
        hx q r h (by omega)]
      rfl
  refine ⟨z, Fan.IsLimit.ab_element_ext (K.dualResolutionTailDegreeFanIsLimit p n) ?_⟩
  intro m
  exact hcoord (n - (p + (m : ℤ))) (p + (m : ℤ)) (by omega)

/-- The original later-tail degree image is characterized by its
original below-cutoff coordinate zeros. -/
theorem dualResolutionTailDegree_mem_range_iff
    (p s n : ℤ) (hps : p ≤ s) (x : (K.dualResolutionTail p).X n) :
    x ∈ Set.range ((K.dualResolutionTailMap p s hps).f n) ↔
      ∀ q r : ℤ, ∀ h : q + r = n, r < s →
        K.dualResolutionTailDegreeProjection p q r n h x = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ q r h hr
    have hn := ConcreteCategory.congr_hom
      (K.dualResolutionTailDegreeProjection_naturality p s q r n hps h) z
    simpa only [ConcreteCategory.comp_apply,
      K.dualResolutionTailDegreeProjection_eq_zero s q r n h hr] using hn
  · intro hx
    exact K.dualResolutionTailDegree_exists_lift_of_below_zero p s n hps x hx

end HomologicalComplex₂
