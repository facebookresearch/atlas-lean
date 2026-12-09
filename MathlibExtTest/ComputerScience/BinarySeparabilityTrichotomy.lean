/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.BinarySeparabilityTrichotomy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for binary separability trichotomy

`MathlibExtTest.ComputerScience.BinarySeparabilityTrichotomy.e` supplies the two standard
basis vectors.
`MathlibExtTest.ComputerScience.BinarySeparabilityTrichotomy.complete_case`,
`MathlibExtTest.ComputerScience.BinarySeparabilityTrichotomy.quasi_case`, and
`MathlibExtTest.ComputerScience.BinarySeparabilityTrichotomy.strict_overlap_case` apply
`Cslib.MachineLearning.BinarySeparability.binary_separability_trichotomy` to spanning datasets
in dimension two: complete separation, quasi-complete separation with an opposing signed pair,
and strict overlap with both opposing pairs. They derive exclusion of the other cases and
interior membership or nonmembership.
-/

public section

set_option autoImplicit false

open scoped InnerProductSpace
open Cslib.MachineLearning.BinarySeparability

namespace MathlibExtTest.ComputerScience.BinarySeparabilityTrichotomy

private noncomputable abbrev e (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ i

public theorem complete_case :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![b 0, b 1]
    let y : Fin 2 → ℝ := ![1, 1]
    ¬ IsQuasiSeparated 2 2 x y ∧ ¬ HasStrictOverlap 2 2 x y ∧
      0 ∉ interior (convexHull ℝ (Set.range (signedVec 2 2 x y))) := by
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 1]
  let y : Fin 2 → ℝ := ![1, 1]
  change ¬ IsQuasiSeparated 2 2 x y ∧ ¬ HasStrictOverlap 2 2 x y ∧
    0 ∉ interior (convexHull ℝ (Set.range (signedVec 2 2 x y)))
  have hs : Submodule.span ℝ (Set.range x) = ⊤ := by
    apply top_unique
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hy : ∀ i, y i = 1 ∨ y i = -1 := by
    intro i
    fin_cases i <;> simp [y]
  have hc : IsCompletelySeparable 2 2 x y := by
    refine ⟨e 0 + e 1, ?_⟩
    intro i
    fin_cases i <;>
      norm_num [x, y, e, inner_add_left, EuclideanSpace.inner_basisFun_real,
        EuclideanSpace.inner_single_right,
        EuclideanSpace.basisFun_apply]
  obtain ⟨ht, heq⟩ := binary_separability_trichotomy 2 2 (by decide) (by decide) x y hy hs
  rcases ht with ht | ht | ht
  · exact ⟨ht.2.1, ht.2.2, fun hi => ht.2.2 (heq.mpr hi)⟩
  · exact (ht.1 hc).elim
  · exact (ht.1 hc).elim

public theorem quasi_case :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![b 0, b 0, b 1]
    let y : Fin 3 → ℝ := ![1, -1, 1]
    ¬ IsCompletelySeparable 2 3 x y ∧ ¬ HasStrictOverlap 2 3 x y ∧
      0 ∉ interior (convexHull ℝ (Set.range (signedVec 2 3 x y))) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 0, e 1]
  let y : Fin 3 → ℝ := ![1, -1, 1]
  change ¬ IsCompletelySeparable 2 3 x y ∧ ¬ HasStrictOverlap 2 3 x y ∧
    0 ∉ interior (convexHull ℝ (Set.range (signedVec 2 3 x y)))
  have hs : Submodule.span ℝ (Set.range x) = ⊤ := by
    apply top_unique
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hy : ∀ i, y i = 1 ∨ y i = -1 := by
    intro i
    fin_cases i <;> simp [y]
  have hq : IsQuasiSeparated 2 3 x y := by
    constructor
    · rintro ⟨w, hm⟩
      have h0 := hm 0
      have h1 := hm 1
      norm_num [x, y, e, EuclideanSpace.inner_basisFun_real,
        EuclideanSpace.inner_single_right] at h0 h1
      linarith
    · refine ⟨e 1, ?_, ?_⟩
      · intro hz
        have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hz
        norm_num [e, EuclideanSpace.basisFun_apply] at hi
      · intro i
        fin_cases i <;>
          norm_num [x, y, e, EuclideanSpace.inner_basisFun_real,
            EuclideanSpace.inner_single_right, EuclideanSpace.basisFun_apply]
  obtain ⟨ht, heq⟩ := binary_separability_trichotomy 2 3 (by decide) (by decide) x y hy hs
  rcases ht with ht | ht | ht
  · exact (ht.2.1 hq).elim
  · exact ⟨ht.1, ht.2.2, fun hi => ht.2.2 (heq.mpr hi)⟩
  · exact (ht.2.1 hq).elim

public theorem strict_overlap_case :
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![b 0, b 0, b 1, b 1]
    let y : Fin 4 → ℝ := ![1, -1, 1, -1]
    ¬ IsCompletelySeparable 2 4 x y ∧ ¬ IsQuasiSeparated 2 4 x y ∧
      0 ∈ interior (convexHull ℝ (Set.range (signedVec 2 4 x y))) := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 0, e 1, e 1]
  let y : Fin 4 → ℝ := ![1, -1, 1, -1]
  change ¬ IsCompletelySeparable 2 4 x y ∧ ¬ IsQuasiSeparated 2 4 x y ∧
    0 ∈ interior (convexHull ℝ (Set.range (signedVec 2 4 x y)))
  have hs : Submodule.span ℝ (Set.range x) = ⊤ := by
    apply top_unique
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hy : ∀ i, y i = 1 ∨ y i = -1 := by
    intro i
    fin_cases i <;> simp [y]
  have ho : HasStrictOverlap 2 4 x y := by
    intro w hw
    by_contra hm
    push Not at hm
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have h3 := hm 3
    norm_num [x, y, e, EuclideanSpace.inner_basisFun_real,
        EuclideanSpace.inner_single_right] at h0 h1 h2 h3
    apply hw
    ext i
    fin_cases i
    · change w.ofLp 0 = 0
      linarith
    · change w.ofLp 1 = 0
      linarith
  obtain ⟨ht, heq⟩ := binary_separability_trichotomy 2 4 (by decide) (by decide) x y hy hs
  rcases ht with ht | ht | ht
  · exact (ht.2.2 ho).elim
  · exact (ht.2.2 ho).elim
  · exact ⟨ht.1, ht.2.1, heq.mp ht.2.2⟩

end MathlibExtTest.ComputerScience.BinarySeparabilityTrichotomy
