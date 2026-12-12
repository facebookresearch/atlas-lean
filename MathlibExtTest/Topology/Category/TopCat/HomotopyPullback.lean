/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Category.TopCat.HomotopyPullback

/-! # A moving family in the homotopy fiber of the identity of the real line -/

open CategoryTheory TopCat
noncomputable section
namespace HomotopyFiberLiftTest
private abbrev R := TopCat.of ℝ
private def paths : R ⟶ pathObject R := TopCat.ofHom (show C(ℝ × I.{0}, ℝ) from
  ⟨fun z ↦ (1 - (I.homeomorph z.2).val) * z.1, by fun_prop⟩).curry

-- The first projection moves along the whole real line. The other projection must be
-- the specified family of paths to zero, not just some family with the same endpoints.
example : ∃! L : R ⟶ homotopyFiber (𝟙 R) 0,
    L ≫ homotopyFiberToTotal (𝟙 R) 0 = 𝟙 R ∧ L ≫ homotopyFiberPath (𝟙 R) 0 = paths := by
  have h₀ : paths ≫ pathEvalZero R = 𝟙 R ≫ 𝟙 R := by
    apply TopCat.ext; intro x
    change (1 - (I.homeomorph.{0} 0).val) * x = x; simp
  have h₁ : paths ≫ pathEvalOne R = TopCat.const (0 : ℝ) := by
    apply TopCat.ext; intro x
    change (1 - (I.homeomorph.{0} 1).val) * x = 0; simp
  let L := homotopyFiberLift (𝟙 R) 0 (𝟙 R) paths h₀ h₁
  have hs : L ≫ homotopyFiberToTotal (𝟙 R) 0 = 𝟙 R := homotopyFiberLift_total ..
  have hp : L ≫ homotopyFiberPath (𝟙 R) 0 = paths := homotopyFiberLift_path ..
  exact ⟨L, ⟨hs, hp⟩, fun g hg ↦ homotopyFiber_hom_ext (𝟙 R) 0
    (hg.1.trans hs.symm) (hg.2.trans hp.symm)⟩

end HomotopyFiberLiftTest
