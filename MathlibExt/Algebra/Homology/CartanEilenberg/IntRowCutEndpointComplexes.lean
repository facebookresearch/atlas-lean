/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowCutAugmentations

/-!
# Cycle and opcycle columns at row-cut endpoints

At an endpoint where the incoming differential is removed, the cut homology column is
isomorphic to the cycle column. At an endpoint where the outgoing differential is removed, it
is isomorphic to the opcycle column.

The endpoint charts are natural in the resolution differential, so they define isomorphisms of
the full nonnegative resolution complexes. They also commute with the augmentations induced by
the input resolution map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v uI

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)
  {I : Type uI} {c : ComplexShape I} (e : c.Embedding (.down ℤ)) [e.IsRelIff]

section Cycles

variable [e.IsTruncGE] {i : I} {p : ℤ} (hi : e.f i = p)
  (hprev : ∀ j, e.f j ≠ (ComplexShape.down ℤ).prev p)

/-- The cut homology complex at the incoming endpoint is isomorphic to the cycle resolution
complex. -/
def rowCutHomologyCyclesIso :
    hHomologyCx (Q.rowCutBicomplex e) p ≅ hCycles Q.bicomplex p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (Q.bicomplex.flip.X (n : ℤ)).stupidTruncHomologyCyclesIso e hi hprev)
    (fun n m _ => by
      change ((Q.bicomplex.flip.X (n : ℤ)).stupidTruncHomologyCyclesIso e hi hprev).hom ≫
          cyclesMap (Q.bicomplex.flip.d (n : ℤ) (m : ℤ)) p =
        homologyMap (stupidTruncMap (Q.bicomplex.flip.d (n : ℤ) (m : ℤ)) e) p ≫
          ((Q.bicomplex.flip.X (m : ℤ)).stupidTruncHomologyCyclesIso e hi hprev).hom
      exact (stupidTruncHomologyCyclesIso_naturality
        (Q.bicomplex.flip.X (n : ℤ)) (Q.bicomplex.flip.X (m : ℤ))
        (Q.bicomplex.flip.d (n : ℤ) (m : ℤ)) e hi hprev).symm)

@[simp]
theorem rowCutHomologyCyclesIso_hom_f (n : ℕ) :
    (Q.rowCutHomologyCyclesIso e hi hprev).hom.f n =
      ((Q.bicomplex.flip.X (n : ℤ)).stupidTruncHomologyCyclesIso e hi hprev).hom := rfl

/-- The incoming-endpoint isomorphism commutes with the cycle augmentation. -/
@[reassoc]
theorem rowCutHomologyCyclesIso_augmentation :
    Q.rowCutHomologyAugmentation e p ≫
        (ChainComplex.single₀ C).map (A.stupidTruncHomologyCyclesIso e hi hprev).hom =
      (Q.rowCutHomologyCyclesIso e hi hprev).hom ≫ Q.cyclesAugmentation p := by
  apply (ChainComplex.toSingle₀Equiv (hHomologyCx (Q.rowCutBicomplex e) p)
    (A.cycles p)).injective
  apply Subtype.ext
  change (Q.rowCutHomologyAugmentation e p).f 0 ≫
      ((ChainComplex.single₀ C).map (A.stupidTruncHomologyCyclesIso e hi hprev).hom).f 0 =
    (Q.rowCutHomologyCyclesIso e hi hprev).hom.f 0 ≫ (Q.cyclesAugmentation p).f 0
  rw [Q.rowCutHomologyAugmentation_f_zero, ChainComplex.single₀_map_f_zero,
    Q.rowCutHomologyCyclesIso_hom_f, Q.cyclesAugmentation_f_zero]
  exact stupidTruncHomologyCyclesIso_naturality (Q.bicomplex.flip.X 0) A Q.aug e hi hprev

end Cycles

section Opcycles

variable [e.IsTruncLE] {i : I} {p : ℤ} (hi : e.f i = p)
  (hnext : ∀ j, e.f j ≠ (ComplexShape.down ℤ).next p)

/-- The cut homology complex at the outgoing endpoint is isomorphic to the opcycle resolution
complex. -/
def rowCutHomologyOpcyclesIso :
    hHomologyCx (Q.rowCutBicomplex e) p ≅ hOpcycles Q.bicomplex p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (Q.bicomplex.flip.X (n : ℤ)).stupidTruncHomologyOpcyclesIso e hi hnext)
    (fun n m hnm => by
      have hnm' : m + 1 = n := by simpa only [ComplexShape.down_Rel] using hnm
      subst n
      simpa only [hOpcycles, ChainComplex.of_d] using (stupidTruncHomologyOpcyclesIso_naturality
        (Q.bicomplex.flip.X ((m + 1 : ℕ) : ℤ)) (Q.bicomplex.flip.X (m : ℤ))
        (Q.bicomplex.flip.d ((m + 1 : ℕ) : ℤ) (m : ℤ)) e hi hnext).symm)

@[simp]
theorem rowCutHomologyOpcyclesIso_hom_f (n : ℕ) :
    (Q.rowCutHomologyOpcyclesIso e hi hnext).hom.f n =
      ((Q.bicomplex.flip.X (n : ℤ)).stupidTruncHomologyOpcyclesIso e hi hnext).hom := rfl

/-- The outgoing-endpoint isomorphism commutes with the opcycle augmentation. -/
@[reassoc]
theorem rowCutHomologyOpcyclesIso_augmentation :
    Q.rowCutHomologyAugmentation e p ≫
        (ChainComplex.single₀ C).map (A.stupidTruncHomologyOpcyclesIso e hi hnext).hom =
      (Q.rowCutHomologyOpcyclesIso e hi hnext).hom ≫ Q.opcyclesAugmentation p := by
  apply (ChainComplex.toSingle₀Equiv (hHomologyCx (Q.rowCutBicomplex e) p)
    (A.opcycles p)).injective
  apply Subtype.ext
  change (Q.rowCutHomologyAugmentation e p).f 0 ≫
      ((ChainComplex.single₀ C).map (A.stupidTruncHomologyOpcyclesIso e hi hnext).hom).f 0 =
    (Q.rowCutHomologyOpcyclesIso e hi hnext).hom.f 0 ≫ (Q.opcyclesAugmentation p).f 0
  rw [Q.rowCutHomologyAugmentation_f_zero, ChainComplex.single₀_map_f_zero,
    Q.rowCutHomologyOpcyclesIso_hom_f, Q.opcyclesAugmentation_f_zero]
  exact stupidTruncHomologyOpcyclesIso_naturality (Q.bicomplex.flip.X 0) A Q.aug e hi hnext

end Opcycles
end CategoryTheory.CartanEilenbergResolutionInt
