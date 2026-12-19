/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationHomotopy
meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero strict compatibility and cone-coordinate homotopies

The cochain complex is ℚ in every integer degree with zero differential.
Its identity inclusion is nonzero. The loop homotopy with component 2·id
in adjacent cochain degrees is strictly compatible with that inclusion.
The induced cone homotopy acts by −2 on the shifted lower coordinate and
by +2 on the upper coordinate. Replacing only the upper loop by 3·id
violates strict compatibility, detected independently on the element 1.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace MappingConeCompatibleHomotopyNonzero

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev F : CochainComplex C ℤ :=
  CochainComplex.of (fun _ => Q) (fun _ => 0) (by intro n; simp)
private abbrev u : F ⟶ F := 𝟙 F

private lemma differential_zero (n m : ℤ) : F.d n m = 0 := by
  simp [F, CochainComplex.of.d]

private def loopComponent (a : ℕ) (n m : ℤ) : F.X n ⟶ F.X m :=
  if m + 1 = n then a • 𝟙 Q else 0

private def loop (a : ℕ) : _root_.Homotopy (0 : F ⟶ F) (0 : F ⟶ F) where
  hom := loopComponent a
  zero n m hrel := by
    change ¬ (m + 1 = n) at hrel
    simp only [loopComponent, ite_eq_right hrel]
  comm n := by
    simp [dNext, prevD, differential_zero, CochainComplex.of.d, HomologicalComplex.zero_f]

private lemma compatible (a : ℕ) (n m : ℤ) :
    u.f n ≫ (loop a).hom n m = (loop a).hom n m ≫ u.f m := by
  simp only [u, HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

private lemma component_adjacent (a : ℕ) (n : ℤ) :
    (loop a).hom n (n - 1) = a • 𝟙 Q := by
  simp [loop, loopComponent]

private lemma scalar_two_one : ((2 : ℕ) • 𝟙 Q).hom (1 : ℚ) = 2 := by
  norm_num [two_nsmul]

private lemma scalar_three_one : ((3 : ℕ) • 𝟙 Q).hom (1 : ℚ) = 3 := by
  norm_num [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul]

example : u.f 0 ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h
  exact one_ne_zero (show (1 : ℚ) = 0 from hx)

example : ¬ (∀ n m : ℤ, u.f n ≫ (loop 3).hom n m =
    (loop 2).hom n m ≫ u.f m) := by
  intro h
  have h10 := h 1 0
  simp only [u, HomologicalComplex.id_f, Category.id_comp, Category.comp_id,
    loop, loopComponent, ite_eq_left (show (0 : ℤ) + 1 = 1 from rfl)] at h10
  have hx := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) h10
  rw [scalar_three_one, scalar_two_one] at hx
  norm_num at hx

private abbrev cone := CochainComplex.mappingCone u

private def H : _root_.Homotopy
    (CochainComplex.mappingCone.map u u (0 : F ⟶ F) (0 : F ⟶ F)
      (by simp only [zero_comp, comp_zero]))
    (CochainComplex.mappingCone.map u u (0 : F ⟶ F) (0 : F ⟶ F)
      (by simp only [zero_comp, comp_zero])) :=
  CochainComplex.mappingCone.mapHomotopyOfCompatible u u (loop 2) (loop 2)
    (by simp only [zero_comp, comp_zero]) (by simp only [zero_comp, comp_zero])
      (compatible 2)

private def upperInput : Q ⟶ cone.X 0 := (CochainComplex.mappingCone.inr u).f 0
private def upperCoordinate : cone.X (-1) ⟶ Q :=
  (CochainComplex.mappingCone.snd u).v (-1) (-1) (by decide)
private def lowerInput : Q ⟶ cone.X (-1) :=
  (CochainComplex.mappingCone.inl u).v 0 (-1) (by decide)
private def lowerCoordinate : cone.X (-2) ⟶ Q :=
  (CochainComplex.mappingCone.fst u).1.v (-2) (-1) (by decide)

private lemma upper_component :
    (upperInput ≫ H.hom 0 (-1)) ≫ upperCoordinate = (2 : ℕ) • 𝟙 Q := by
  dsimp only [upperInput, H, upperCoordinate, CochainComplex.mappingCone.mapHomotopyOfCompatible]
  erw [CochainComplex.mappingCone.mapCompatibleHomotopyHom_inr,
    Category.assoc, CochainComplex.mappingCone.inr_f_snd_v, Category.comp_id]
  all_goals exact component_adjacent 2 0

private lemma lower_component :
    (lowerInput ≫ H.hom (-1) (-2)) ≫ lowerCoordinate = -((2 : ℕ) • 𝟙 Q) := by
  dsimp only [lowerInput, H, lowerCoordinate, CochainComplex.mappingCone.mapHomotopyOfCompatible]
  erw [CochainComplex.mappingCone.mapCompatibleHomotopyHom_inl,
    Preadditive.neg_comp, Category.assoc,
    CochainComplex.mappingCone.inl_v_fst_v, Category.comp_id]
  all_goals simpa using congrArg Neg.neg (component_adjacent 2 0)

example : upperCoordinate.hom ((H.hom 0 (-1)).hom (upperInput.hom (1 : ℚ))) = 2 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) upper_component
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h.trans scalar_two_one

example : lowerCoordinate.hom ((H.hom (-1) (-2)).hom (lowerInput.hom (1 : ℚ))) = -2 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) lower_component
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h.trans
    (by simpa only [ModuleCat.hom_neg, LinearMap.neg_apply] using congrArg Neg.neg scalar_two_one)

example : H.hom (-1) (-2) ≠ 0 := by
  intro hzero
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) lower_component
  simp only [hzero, comp_zero, zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply,
    ModuleCat.hom_neg, LinearMap.neg_apply, scalar_two_one] at h
  norm_num at h

example : H.hom 0 0 = 0 := H.zero 0 0 (by decide)

section GenericBinaryBiproducts

universe v u

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasBinaryBiproducts D]
  {A₀ A₁ B₀ B₁ : CochainComplex D ℤ}
  (a : A₀ ⟶ A₁) (b : B₀ ⟶ B₁)
  {f₀ g₀ : A₀ ⟶ B₀} {f₁ g₁ : A₁ ⟶ B₁}
  (h₀ : _root_.Homotopy f₀ g₀) (h₁ : _root_.Homotopy f₁ g₁)

example (n m : ℤ) :
    (CochainComplex.mappingCone.inl a).v (n + 1) n (by omega) ≫
        CochainComplex.mappingCone.mapCompatibleHomotopyHom a b h₀ h₁ n m =
      -(h₀.hom (n + 1) (m + 1)) ≫
        (CochainComplex.mappingCone.inl b).v (m + 1) m (by omega) :=
  CochainComplex.mappingCone.mapCompatibleHomotopyHom_inl a b h₀ h₁ n m

example (n m : ℤ) :
    (CochainComplex.mappingCone.inr a).f n ≫
        CochainComplex.mappingCone.mapCompatibleHomotopyHom a b h₀ h₁ n m =
      h₁.hom n m ≫ (CochainComplex.mappingCone.inr b).f m :=
  CochainComplex.mappingCone.mapCompatibleHomotopyHom_inr a b h₀ h₁ n m

end GenericBinaryBiproducts

end MappingConeCompatibleHomotopyNonzero
