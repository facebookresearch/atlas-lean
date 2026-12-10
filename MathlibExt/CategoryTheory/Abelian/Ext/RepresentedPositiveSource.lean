/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RepresentedSourceMaps

/-!
# Source maps on actual represented resolution cycles

For an ordinary representation by $Z$, a closed coefficient value in an injective resolution
has its actual inverse Hom representative $Z\to I^q$. A source map $W\to Z$ precomposes this
representative. The target representation gives a closed coefficient value, whose native Ext
class is the precomposed original class. Incoming boundaries and the published quotient charts
retain these same values. No equation about the desired derived transport is an input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory.AdditiveHomRepresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  [EnoughInjectives C] [HasExt.{w} C]
  {Z W T : C} {G H J : C ⥤ AddCommGrpCat.{w}}
  [G.Additive] [H.Additive] [J.Additive]
  (ρ : AdditiveHomRepresentation Z G) (σ : AdditiveHomRepresentation W H)

/-- Precompose the actual inverse Hom representative of a closed positive coefficient value.
The result is closed by the given ordinary representation naturalities. -/
def sourcePositiveCycleMap (a : W ⟶ Z) (Q : C) (n : ℕ) :
    Abelian.resolvedPositiveCycles G Q n →+ Abelian.resolvedPositiveCycles H Q n where
  toFun z :=
    ⟨σ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
        (a ≫ Abelian.resolvedPositiveHomRepresentative Z G ρ.equiv Q n z), by
      change H.map ((injectiveResolution Q).cocomplex.d (n + 1) (n + 2))
        (σ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
          (a ≫ Abelian.resolvedPositiveHomRepresentative Z G ρ.equiv Q n z)) = 0
      rw [← σ.naturality, Category.assoc,
        Abelian.resolvedPositiveHomRepresentative_closed Z G ρ.equiv
          (fun f x => ρ.naturality f x), CategoryTheory.Limits.comp_zero, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    change σ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
        (a ≫ (ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))).symm 0) = 0
    rw [map_zero, CategoryTheory.Limits.comp_zero, map_zero]
  map_add' z z' := by
    apply Subtype.ext
    change σ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
        (a ≫ (ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))).symm
          (z.val + z'.val)) =
      σ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
        (a ≫ (ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))).symm z.val) +
      σ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
        (a ≫ (ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))).symm z'.val)
    rw [map_add, Preadditive.comp_add, map_add]

/-- The source cycle map has exactly the actual represented precomposition value. -/
@[simp]
theorem sourcePositiveCycleMap_val (a : W ⟶ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    (ρ.sourcePositiveCycleMap σ a Q n z).val =
      σ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
        (a ≫ Abelian.resolvedPositiveHomRepresentative Z G ρ.equiv Q n z) := rfl

/-- Inverting the target ordinary representation recovers actual Hom precomposition. -/
@[simp]
theorem sourcePositiveCycleMap_representative (a : W ⟶ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    Abelian.resolvedPositiveHomRepresentative W H σ.equiv Q n
        (ρ.sourcePositiveCycleMap σ a Q n z) =
      a ≫ Abelian.resolvedPositiveHomRepresentative Z G ρ.equiv Q n z :=
  (σ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))).symm_apply_apply _

/-- An actual natural transformation acts on the cycle values by its native representing map. -/
theorem sourcePositiveCycleMap_transformation (η : G ⟶ H) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    (ρ.sourcePositiveCycleMap σ (ρ.representingMap σ η) Q n z).val =
      η.app ((injectiveResolution Q).cocomplex.X (n + 1)) z.val := by
  rw [sourcePositiveCycleMap_val]
  have h := ρ.representingMap_apply σ η
    ((injectiveResolution Q).cocomplex.X (n + 1))
    (Abelian.resolvedPositiveHomRepresentative Z G ρ.equiv Q n z)
  rw [Abelian.resolvedPositiveHomRepresentative_value] at h
  exact h.symm

/-- Native Ext precomposition agrees with the actual source-transformed resolution
representative. -/
theorem sourcePositiveCycleMap_extMk (a : W ⟶ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    Abelian.resolvedPositiveExtCycleMap W H σ.equiv
        (fun f x => σ.naturality f x) Q n (ρ.sourcePositiveCycleMap σ a Q n z) =
      (Abelian.Ext.mk₀ a).comp
        (Abelian.resolvedPositiveExtCycleMap Z G ρ.equiv
          (fun f x => ρ.naturality f x) Q n z) (zero_add (n + 1)) := by
  rw [Abelian.resolvedPositiveExtCycleMap_apply,
    Abelian.resolvedPositiveExtCycleMap_apply, sourcePositiveCycleMap_representative]
  exact ((injectiveResolution Q).mk₀_comp_extMk
    (Abelian.resolvedPositiveHomRepresentative Z G ρ.equiv Q n z) (n + 2) rfl
    (Abelian.resolvedPositiveHomRepresentative_closed Z G ρ.equiv
      (fun f x => ρ.naturality f x) Q n z) a).symm

/-- A concrete incoming boundary transforms to a concrete incoming boundary with the same source
precomposition formula in the predecessor degree. -/
theorem sourcePositiveCycleMap_boundary (a : W ⟶ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n)
    (t : G.obj ((injectiveResolution Q).cocomplex.X n))
    (ht : G.map ((injectiveResolution Q).cocomplex.d n (n + 1)) t = z.val) :
    H.map ((injectiveResolution Q).cocomplex.d n (n + 1))
        (σ.equiv ((injectiveResolution Q).cocomplex.X n)
          (a ≫ (ρ.equiv ((injectiveResolution Q).cocomplex.X n)).symm t)) =
      (ρ.sourcePositiveCycleMap σ a Q n z).val := by
  rw [← σ.naturality, Category.assoc, ← ρ.symm_naturality, ht,
    sourcePositiveCycleMap_val]
  rfl

/-- The source map preserves the actual kernel of the positive Ext cycle projection. -/
theorem sourcePositiveCycleMap_kernel (a : W ⟶ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n)
    (hz : Abelian.resolvedPositiveExtCycleMap Z G ρ.equiv
      (fun f x => ρ.naturality f x) Q n z = 0) :
    Abelian.resolvedPositiveExtCycleMap W H σ.equiv
      (fun f x => σ.naturality f x) Q n (ρ.sourcePositiveCycleMap σ a Q n z) = 0 := by
  rw [sourcePositiveCycleMap_extMk, hz, Abelian.Ext.comp_zero]

/-- Identity source maps preserve every actual represented positive cycle. -/
@[simp]
theorem sourcePositiveCycleMap_id (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    ρ.sourcePositiveCycleMap ρ (𝟙 Z) Q n z = z := by
  apply Subtype.ext
  change ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))
      ((𝟙 Z) ≫ (ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1))).symm z.val) = z.val
  rw [Category.id_comp, (ρ.equiv _).apply_symm_apply]

/-- Successive source maps give the actual composed source cycle, in contravariant order. -/
theorem sourcePositiveCycleMap_comp (τ : AdditiveHomRepresentation T J)
    (a : W ⟶ Z) (b : T ⟶ W) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    σ.sourcePositiveCycleMap τ b Q n (ρ.sourcePositiveCycleMap σ a Q n z) =
      ρ.sourcePositiveCycleMap τ (b ≫ a) Q n z := by
  apply Subtype.ext
  rw [sourcePositiveCycleMap_val, sourcePositiveCycleMap_representative,
    sourcePositiveCycleMap_val, Category.assoc]

/-- Addition of source maps gives the sum of their actual cycle images. -/
theorem sourcePositiveCycleMap_add_source (a b : W ⟶ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    ρ.sourcePositiveCycleMap σ (a + b) Q n z =
      ρ.sourcePositiveCycleMap σ a Q n z + ρ.sourcePositiveCycleMap σ b Q n z := by
  apply Subtype.ext
  simp only [sourcePositiveCycleMap_val, Preadditive.add_comp, map_add]

/-- Quotient source transport is constructed from the native Ext source map and the actual
surjective cycle charts. Its next lemma identifies its representative formula. -/
def sourcePositiveQuotientMap (a : W ⟶ Z) (Q : C) (n : ℕ) :
    (Abelian.resolvedPositiveCycles G Q n ⧸
        (Abelian.resolvedPositiveExtCycleMap Z G ρ.equiv
          (fun f x => ρ.naturality f x) Q n).ker) →+
      (Abelian.resolvedPositiveCycles H Q n ⧸
        (Abelian.resolvedPositiveExtCycleMap W H σ.equiv
          (fun f x => σ.naturality f x) Q n).ker) :=
  (Abelian.resolvedPositiveExtQuotientEquiv W H σ.equiv
      (fun f x => σ.naturality f x) Q n).symm.toAddMonoidHom.comp
    ((((Abelian.extFunctor.{w} (n + 1)).map a.op).app Q).hom.comp
      (Abelian.resolvedPositiveExtQuotientEquiv Z G ρ.equiv
        (fun f x => ρ.naturality f x) Q n).toAddMonoidHom)

/-- The quotient transport is the quotient of the actual transformed cycle. -/
@[simp]
theorem sourcePositiveQuotientMap_mk (a : W ⟶ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    ρ.sourcePositiveQuotientMap σ a Q n (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (ρ.sourcePositiveCycleMap σ a Q n z) := by
  apply (Abelian.resolvedPositiveExtQuotientEquiv W H σ.equiv
    (fun f x => σ.naturality f x) Q n).injective
  change (Abelian.resolvedPositiveExtQuotientEquiv W H σ.equiv
      (fun f x => σ.naturality f x) Q n)
      ((Abelian.resolvedPositiveExtQuotientEquiv W H σ.equiv
        (fun f x => σ.naturality f x) Q n).symm
        ((((Abelian.extFunctor.{w} (n + 1)).map a.op).app Q)
          ((Abelian.resolvedPositiveExtQuotientEquiv Z G ρ.equiv
            (fun f x => ρ.naturality f x) Q n) (QuotientAddGroup.mk z)))) = _
  rw [AddEquiv.apply_symm_apply, Abelian.resolvedPositiveExtQuotientEquiv_mk,
    Abelian.resolvedPositiveExtQuotientEquiv_mk]
  exact (ρ.sourcePositiveCycleMap_extMk σ a Q n z).symm

/-- A source map followed by a concrete resolution lift preserves the original native Ext class
representative, using the native two variance formulas. -/
theorem extMk_source_resolution (a : W ⟶ Z) {Q Q' : C}
    (R : InjectiveResolution Q) (R' : InjectiveResolution Q')
    {g : Q ⟶ Q'} (φ : InjectiveResolution.Hom R R' g) (n : ℕ)
    (f : Z ⟶ R.cocomplex.X (n + 1))
    (hf : f ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    ((Abelian.Ext.mk₀ a).comp (R.extMk f (n + 2) rfl hf) (zero_add (n + 1))).comp
        (Abelian.Ext.mk₀ g) (add_zero (n + 1)) =
      R'.extMk ((a ≫ f) ≫ φ.hom.f (n + 1)) (n + 2) rfl (by
        simp [Category.assoc, reassoc_of% hf]) := by
  rw [R.mk₀_comp_extMk, R.extMk_comp_mk₀]

end CategoryTheory.AdditiveHomRepresentation
