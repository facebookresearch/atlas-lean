/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.Homology

/-!
# The cycle pullback when a spectral interval is extended on the left

Extending the left interval decreases its cycle object and keeps the
incoming boundary. The square of the two cycle-to-page projections
is a pullback. The pullback description follows from the monic page map and
the cokernel description of the old page.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uD vD uI vI

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type uI} [Category.{vI} I] (X : SpectralObject D I)
  {a' a b c d : I} (u : a' ⟶ a) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- The comparison keeps the cycle inclusion and page projection. -/
def initialCycleLeftPullbackIso :
    X.cycles (u ≫ f) g n₁ ≅
      pullback (X.πE f g h n₀ n₁ n₂ hn₁ hn₂)
        (X.map (u ≫ f) g h f g h
          (fourδ₁Toδ₀ u f g h (u ≫ f) rfl) n₀ n₁ n₂ hn₁ hn₂) := by
  let α := threeδ₁Toδ₀ u f g (u ≫ f) rfl
  let κ := X.cyclesMap (u ≫ f) g f g α n₁
  let μ := X.map (u ≫ f) g h f g h
    (fourδ₁Toδ₀ u f g h (u ≫ f) rfl) n₀ n₁ n₂ hn₁ hn₂
  let πnew := X.πE (u ≫ f) g h n₀ n₁ n₂ hn₁ hn₂
  let πold := X.πE f g h n₀ n₁ n₂ hn₁ hn₂
  have hκ : κ ≫ X.iCycles f g n₁ = X.iCycles (u ≫ f) g n₁ := by
    simpa only [κ, Functor.map_id, Category.comp_id] using
      X.cyclesMap_i (u ≫ f) g f g α (𝟙 (mk₁ g)) n₁
  letI : Mono κ := mono_of_mono_fac hκ
  letI : Mono μ := by dsimp only [μ]; infer_instance
  letI : Epi πnew := by dsimp only [πnew]; infer_instance
  letI : Epi πold := by dsimp only [πold]; infer_instance
  have hπ : πnew ≫ μ = κ ≫ πold := by
    exact X.πE_map (u ≫ f) g h f g h
      (fourδ₁Toδ₀ u f g h (u ≫ f) rfl) α n₀ n₁ n₂
      (by cat_disch) hn₁ hn₂
  have hb : X.δToCycles (u ≫ f) g h n₀ n₁ hn₁ ≫ κ =
      X.δToCycles f g h n₀ n₁ hn₁ := by
    apply (cancel_mono (X.iCycles f g n₁)).1
    rw [Category.assoc, hκ, δToCycles_iCycles, δToCycles_iCycles]
  let hs := X.cokernelSequenceCyclesE_exact f g h n₀ n₁ n₂ hn₁ hn₂
  have hq : X.δToCycles f g h n₀ n₁ hn₁ ≫ cokernel.π κ = 0 := by
    rw [← hb, Category.assoc, cokernel.condition, comp_zero]
  let t : X.E f g h n₀ n₁ n₂ hn₁ hn₂ ⟶ cokernel κ :=
    hs.desc (cokernel.π κ) hq
  have ht : πold ≫ t = cokernel.π κ := hs.g_desc _ _
  have hμ : μ ≫ t = 0 := by
    apply (cancel_epi πnew).1
    rw [← Category.assoc, hπ, Category.assoc, ht, cokernel.condition, comp_zero]
  have hfst : pullback.fst πold μ ≫ cokernel.π κ = 0 := by
    rw [← ht, ← Category.assoc, pullback.condition, Category.assoc, hμ, comp_zero]
  let v := Abelian.monoLift κ (pullback.fst πold μ) hfst
  have hvκ : v ≫ κ = pullback.fst πold μ := Abelian.monoLift_comp _ _ _
  have hvπ : v ≫ πnew = pullback.snd πold μ := by
    apply (cancel_mono μ).1
    rw [Category.assoc, hπ, ← Category.assoc, hvκ, pullback.condition]
  refine
    { hom := pullback.lift κ πnew hπ.symm
      inv := v
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono κ).1
    rw [Category.assoc, hvκ, pullback.lift_fst, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hvκ, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, hvπ, Category.id_comp]

@[reassoc]
theorem initialCycleLeftPullbackIso_fst :
    (X.initialCycleLeftPullbackIso u f g h n₀ n₁ n₂ hn₁ hn₂).hom ≫
        pullback.fst _ _ =
      X.cyclesMap (u ≫ f) g f g (threeδ₁Toδ₀ u f g (u ≫ f) rfl) n₁ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem initialCycleLeftPullbackIso_snd :
    (X.initialCycleLeftPullbackIso u f g h n₀ n₁ n₂ hn₁ hn₂).hom ≫
        pullback.snd _ _ = X.πE (u ≫ f) g h n₀ n₁ n₂ hn₁ hn₂ :=
  pullback.lift_snd _ _ _

end CategoryTheory.Abelian.SpectralObject
