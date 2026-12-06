/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1128

/-! # Tests for the refutation of Erdős Problem 1128 -/

namespace MathlibExtTest.Combinatorics.ErdosProblem1128

open MathlibExt.Combinatorics.ErdosProblem1128Wanted
open scoped Cardinal

-- The refutation yields `ℵ₁`-sized types with a colouring admitting no
-- countable monochromatic sub-box.
example : ∃ (A B C : Type), #A = Cardinal.aleph 1 ∧ #B = Cardinal.aleph 1 ∧
    #C = Cardinal.aleph 1 ∧ ∃ (f : A → B → C → Fin 2),
    ∀ (A₁ : Set A) (B₁ : Set B) (C₁ : Set C), #A₁ = Cardinal.aleph 0 →
      #B₁ = Cardinal.aleph 0 → #C₁ = Cardinal.aleph 0 →
      ¬ IsMonochromaticBox f A₁ B₁ C₁ := by
  have h := monochromaticBoxClaim_refuted
  unfold monochromaticBoxClaim at h
  push Not at h
  exact h

-- A constant colouring does admit a countable monochromatic sub-box.
example : ∃ (A₁ : Set (Cardinal.aleph (1 : Ordinal.{0})).out),
    #A₁ = Cardinal.aleph 0 ∧
    IsMonochromaticBox (fun _ _ _ => (0 : Fin 2)) A₁ A₁ A₁ := by
  have hle : Cardinal.aleph 0 ≤ #((Cardinal.aleph (1 : Ordinal.{0})).out) := by
    rw [Cardinal.mk_out]
    exact Cardinal.aleph_le_aleph.mpr (by simp)
  obtain ⟨A₁, hA₁⟩ := Cardinal.le_mk_iff_exists_set.mp hle
  exact ⟨A₁, hA₁, 0, fun _ _ _ _ _ _ => rfl⟩

-- A varying colouring on a two-point box is not monochromatic.
example : ¬ IsMonochromaticBox (fun a _ _ : Fin 2 => a)
    Set.univ Set.univ Set.univ := by
  rintro ⟨c, hc⟩
  have h0 := hc 0 (Set.mem_univ 0) 0 (Set.mem_univ 0) 0 (Set.mem_univ 0)
  have h1 := hc 1 (Set.mem_univ 1) 0 (Set.mem_univ 0) 0 (Set.mem_univ 0)
  dsimp only at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

end MathlibExtTest.Combinatorics.ErdosProblem1128
