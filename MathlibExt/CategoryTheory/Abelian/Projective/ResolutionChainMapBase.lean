/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison

/-!
# Original base maps of native projective-resolution chain maps

Every actual chain map of given native projective resolutions descends
through the original cokernel augmentation. Identity and composition
retain the original base maps, and native homotopies give the same base
map. No augmented base map or comparison is supplied as an outcome.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Homotopy

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
variable (S : ProjectiveResolution Z)

/-- The original degree-zero composite annihilates the original source differential. -/
theorem chainMap_augmentation_closed (u : P.complex ⟶ Q.complex) :
    P.complex.d 1 0 ≫ (u.f 0 ≫ Q.π.f 0) = 0 := by
  rw [← Category.assoc, ← u.comm 1 0, Category.assoc, Q.complex_d_comp_π_f_zero,
    comp_zero]

/-- The actual chain map descends through the native original source cokernel. -/
def chainBaseMap (u : P.complex ⟶ Q.complex) : X ⟶ Y :=
  P.isColimitCokernelCofork.desc
    (CokernelCofork.ofπ (u.f 0 ≫ Q.π.f 0) (chainMap_augmentation_closed P Q u))

@[reassoc (attr := simp)]
theorem chainBaseMap_fac (u : P.complex ⟶ Q.complex) :
    P.π.f 0 ≫ chainBaseMap P Q u = u.f 0 ≫ Q.π.f 0 :=
  P.isColimitCokernelCofork.fac _ WalkingParallelPair.one

/-- The original chain map becomes a native augmented resolution morphism with its earned base. -/
def homOfChainMap (u : P.complex ⟶ Q.complex) :
    ProjectiveResolution.Hom P Q (chainBaseMap P Q u) where
  hom := u
  hom_f_zero_comp_π_f_zero := by
    rw [ChainComplex.single₀_map_f_zero]
    exact (chainBaseMap_fac P Q u).symm

@[simp] theorem homOfChainMap_hom (u : P.complex ⟶ Q.complex) :
    (homOfChainMap P Q u).hom = u := rfl

/-- An already augmented native morphism retains its original base map exactly. -/
theorem chainBaseMap_of_hom {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) :
    chainBaseMap P Q φ.hom = f := by
  apply (cancel_epi (P.π.f 0)).1
  rw [chainBaseMap_fac, φ.hom_f_zero_comp_π_f_zero, ChainComplex.single₀_map_f_zero]

@[simp] theorem chainBaseMap_id : chainBaseMap P P (𝟙 P.complex) = 𝟙 X := by
  apply (cancel_epi (P.π.f 0)).1
  simp only [chainBaseMap_fac, HomologicalComplex.id_f, Category.id_comp, Category.comp_id]

@[reassoc]
theorem chainBaseMap_comp (u : P.complex ⟶ Q.complex) (v : Q.complex ⟶ S.complex) :
    chainBaseMap P S (u ≫ v) = chainBaseMap P Q u ≫ chainBaseMap Q S v := by
  apply (cancel_epi (P.π.f 0)).1
  rw [chainBaseMap_fac, HomologicalComplex.comp_f, Category.assoc,
    ← chainBaseMap_fac Q S v, ← Category.assoc, ← chainBaseMap_fac P Q u,
    Category.assoc]

/-- Actual native homotopies retain the original augmented degree-zero composite. -/
theorem augmentation_eq_of_homotopy {u v : P.complex ⟶ Q.complex} (H : Homotopy u v) :
    u.f 0 ≫ Q.π.f 0 = v.f 0 ≫ Q.π.f 0 := by
  have h := congrArg (fun k => k ≫ Q.π.f 0) (H.comm 0)
  rw [dNext_zero_chainComplex, prevD_eq H.hom (by simp : (ComplexShape.down ℕ).Rel 1 0)] at h
  simpa only [zero_add, Preadditive.add_comp, zero_comp, Category.assoc,
    Q.complex_d_comp_π_f_zero, comp_zero] using h

/-- The earned original base map depends only on the actual native homotopy class. -/
theorem chainBaseMap_eq_of_homotopy {u v : P.complex ⟶ Q.complex} (H : Homotopy u v) :
    chainBaseMap P Q u = chainBaseMap P Q v := by
  apply (cancel_epi (P.π.f 0)).1
  rw [chainBaseMap_fac, chainBaseMap_fac]
  exact augmentation_eq_of_homotopy P Q H

/-- The native comparison with any augmented lift of its base is an actual homotopy. -/
def chainMapComparisonHomotopy (u : P.complex ⟶ Q.complex)
    (φ : ProjectiveResolution.Hom P Q (chainBaseMap P Q u)) : Homotopy u φ.hom :=
  liftHomotopy (chainBaseMap P Q u) u φ.hom (homOfChainMap P Q u).hom_comp_π φ.hom_comp_π

end CategoryTheory.ProjectiveResolution
