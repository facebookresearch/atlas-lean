/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMSimplexMapCriterion

/-!
# Monic and epic simplex maps in the evaluated Eilenberg–Moore bar

The simplex factorization is a split epimorphism followed by a split monomorphism.
Opposition reverses the order, so the bar map is a split epimorphism followed by a
split monomorphism. If the composite is monic (resp. epic), its first (resp. last)
factor is invertible. The isomorphism criterion for the original bar then detects
which simplex factor is invertible unless the algebra action already is.
-/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem face_splitMono {n : ℕ} (i : Fin (n + 2)) :
    IsSplitMono (SimplexCategory.δ i) := by
  cases i using Fin.lastCases with
  | last =>
    exact IsSplitMono.mk' ⟨SimplexCategory.σ (Fin.last n), SimplexCategory.δ_comp_σ_succ⟩
  | cast i => exact IsSplitMono.mk' ⟨SimplexCategory.σ i, SimplexCategory.δ_comp_σ_self⟩

private theorem mono_split {X Y : SimplexCategory} (f : X ⟶ Y) [Mono f] : IsSplitMono f := by
  refine SimplexCategory.mono_induction (motive := fun _ _ g ↦ IsSplitMono g)
    (fun _ ↦ inferInstance) (fun g i hg ↦ ?_) f
  let : IsSplitMono g := hg
  let : IsSplitMono (SimplexCategory.δ i) := face_splitMono i
  infer_instance

/-- The evaluated Eilenberg–Moore bar map on `f.op` is monic exactly when `f` is epic
or the algebra action is invertible. -/
theorem emEvaluatedAugmented_map_mono_iff (A : T.Algebra)
    {X Y : SimplexCategory} (f : X ⟶ Y) :
    Mono ((emEvaluatedAugmented A).left.map f.op) ↔ Epi f ∨ IsIso A.a := by
  let B := (emEvaluatedAugmented A).left
  change Mono (B.map f.op) ↔ _
  constructor
  · intro h
    let : Mono (B.map f.op) := h
    obtain ⟨F⟩ := Limits.HasStrongEpiMonoFactorisations.has_fac f
    let : IsSplitMono F.m := mono_split F.m
    have hfac : B.map F.m.op ≫ B.map F.e.op = B.map f.op := by
      rw [← B.map_comp, ← op_comp, F.fac]
    let : Mono (B.map F.m.op) := mono_of_mono_fac hfac
    rcases (emEvaluatedAugmented_map_isIso_iff A F.m).mp
        (isIso_of_mono_of_isSplitEpi (B.map F.m.op)) with hm | ha
    · let : IsIso F.m := hm
      exact Or.inl (F.fac ▸ (inferInstance : Epi (F.e ≫ F.m)))
    · exact Or.inr ha
  · rintro (hf | ha)
    · let : Epi f := hf
      let : IsSplitEpi f := isSplitEpi_of_epi f
      infer_instance
    · let : IsIso (B.map f.op) :=
        (emEvaluatedAugmented_map_isIso_iff A f).mpr (Or.inr ha)
      infer_instance

/-- The evaluated Eilenberg–Moore bar map on `f.op` is epic exactly when `f` is monic
or the algebra action is invertible. -/
theorem emEvaluatedAugmented_map_epi_iff (A : T.Algebra)
    {X Y : SimplexCategory} (f : X ⟶ Y) :
    Epi ((emEvaluatedAugmented A).left.map f.op) ↔ Mono f ∨ IsIso A.a := by
  let B := (emEvaluatedAugmented A).left
  change Epi (B.map f.op) ↔ _
  constructor
  · intro h
    let : Epi (B.map f.op) := h
    obtain ⟨F⟩ := Limits.HasStrongEpiMonoFactorisations.has_fac f
    let : IsSplitEpi F.e := isSplitEpi_of_epi F.e
    have hfac : B.map F.m.op ≫ B.map F.e.op = B.map f.op := by
      rw [← B.map_comp, ← op_comp, F.fac]
    let : Epi (B.map F.e.op) := epi_of_epi_fac hfac
    rcases (emEvaluatedAugmented_map_isIso_iff A F.e).mp
        (isIso_of_epi_of_isSplitMono (B.map F.e.op)) with he | ha
    · let : IsIso F.e := he
      exact Or.inl (F.fac ▸ (inferInstance : Mono (F.e ≫ F.m)))
    · exact Or.inr ha
  · rintro (hf | ha)
    · let : Mono f := hf
      let : IsSplitMono f := mono_split f
      infer_instance
    · let : IsIso (B.map f.op) :=
        (emEvaluatedAugmented_map_isIso_iff A f).mpr (Or.inr ha)
      infer_instance

end CategoryTheory.Monad
