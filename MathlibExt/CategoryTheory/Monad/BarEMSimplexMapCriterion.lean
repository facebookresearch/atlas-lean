/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMDegeneracyCriterion
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-! # Isomorphisms of the evaluated Eilenberg–Moore bar on simplex maps -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem simplex_face_splitMono {n : ℕ} (i : Fin (n + 2)) :
    IsSplitMono (SimplexCategory.δ i) := by
  cases i using Fin.lastCases with
  | last =>
    exact IsSplitMono.mk' ⟨SimplexCategory.σ (Fin.last n), SimplexCategory.δ_comp_σ_succ⟩
  | cast i => exact IsSplitMono.mk' ⟨SimplexCategory.σ i, SimplexCategory.δ_comp_σ_self⟩

private theorem simplex_mono_split {X Y : SimplexCategory} (f : X ⟶ Y) [Mono f] :
    IsSplitMono f := by
  refine SimplexCategory.mono_induction (motive := fun _ _ g ↦ IsSplitMono g)
    (fun _ ↦ inferInstance) (fun g i hg ↦ ?_) f
  let : IsSplitMono g := hg
  let : IsSplitMono (SimplexCategory.δ i) := simplex_face_splitMono i
  infer_instance

private theorem bar_map_epi_detect (A : T.Algebra) {X Y : SimplexCategory} (f : X ⟶ Y) [Epi f] :
    IsIso ((emEvaluatedAugmented A).left.map f.op) → IsIso f ∨ IsIso A.a := by
  let B := (emEvaluatedAugmented A).left
  refine SimplexCategory.epi_induction
    (motive := fun _ _ g ↦ IsIso (B.map g.op) → IsIso g ∨ IsIso A.a)
    (fun _ _ ↦ Or.inl inferInstance) (fun g i _ h ↦ ?_) f
  rw [op_comp, B.map_comp] at h
  let : IsIso (B.map g.op ≫ B.map (SimplexCategory.σ i).op) := h
  let : Epi (B.map (SimplexCategory.σ i).op) := epi_of_epi_fac
    (rfl : B.map g.op ≫ B.map (SimplexCategory.σ i).op =
      B.map g.op ≫ B.map (SimplexCategory.σ i).op)
  have hσ := SimplexCategory.δ_comp_σ_self (i := i)
  let : IsSplitEpi (SimplexCategory.σ i) := IsSplitEpi.mk' ⟨_, hσ⟩
  exact Or.inr ((emEvaluatedAugmented_degeneracy_isIso_iff A i).mp
    (isIso_of_epi_of_isSplitMono (B.map (SimplexCategory.σ i).op)))

private theorem bar_map_epi_isIso (A : T.Algebra) [IsIso A.a]
    {X Y : SimplexCategory} (f : X ⟶ Y) [Epi f] :
    IsIso ((emEvaluatedAugmented A).left.map f.op) := by
  let B := (emEvaluatedAugmented A).left
  refine SimplexCategory.epi_induction (motive := fun _ _ g ↦ IsIso (B.map g.op))
    (fun x ↦ by rw [op_id, B.map_id]; infer_instance) (fun g i hg ↦ ?_) f
  rw [op_comp, B.map_comp]
  exact IsIso.comp_isIso' hg
    ((emEvaluatedAugmented_degeneracy_isIso_iff A i).mpr inferInstance)

/-- An original evaluated bar map is invertible precisely when its simplex morphism is
invertible or the algebra action is. In particular every noninvertible simplex morphism,
including a nonidentity endomorphism, detects invertibility of the action. -/
theorem emEvaluatedAugmented_map_isIso_iff (A : T.Algebra)
    {X Y : SimplexCategory} (f : X ⟶ Y) :
    IsIso ((emEvaluatedAugmented A).left.map f.op) ↔ IsIso f ∨ IsIso A.a := by
  let B := (emEvaluatedAugmented A).left
  change IsIso (B.map f.op) ↔ _
  obtain ⟨F⟩ := Limits.HasStrongEpiMonoFactorisations.has_fac f
  let : IsSplitMono F.m := simplex_mono_split F.m
  let s := (IsSplitMono.exists_splitMono (f := F.m)).some
  let : IsSplitEpi s.retraction := IsSplitEpi.mk' ⟨F.m, s.id⟩
  have hfac : B.map F.m.op ≫ B.map F.e.op = B.map f.op := by
    rw [← B.map_comp, ← op_comp, F.fac]
  have hret : B.map s.retraction.op ≫ B.map F.m.op = 𝟙 _ := by
    rw [← B.map_comp, ← op_comp, s.id, op_id, B.map_id]
  constructor
  · intro h
    let : IsIso (B.map f.op) := h
    let : Mono (B.map F.m.op) := mono_of_mono_fac hfac
    let : IsIso (B.map F.m.op) := isIso_of_mono_of_isSplitEpi _
    have he := IsIso.of_isIso_fac_left hfac
    have hr := IsIso.of_isIso_fac_right hret
    rcases bar_map_epi_detect A F.e he with h₁ | ha
    · rcases bar_map_epi_detect A s.retraction hr with h₂ | ha
      · let : IsIso s.retraction := h₂
        exact Or.inl (F.fac ▸ IsIso.comp_isIso' h₁ (IsIso.of_isIso_fac_right s.id))
      · exact Or.inr ha
    · exact Or.inr ha
  · rintro (hf | ha)
    · let : IsIso f := hf
      infer_instance
    · let : IsIso A.a := ha
      let : IsIso (B.map s.retraction.op) := bar_map_epi_isIso A s.retraction
      exact hfac ▸ IsIso.comp_isIso' (IsIso.of_isIso_fac_left hret) (bar_map_epi_isIso A F.e)

end CategoryTheory.Monad
