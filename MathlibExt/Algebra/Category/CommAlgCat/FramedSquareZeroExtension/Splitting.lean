/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Morphisms
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Split

/-!
# Algebra sections and split framed square-zero extensions

A genuine algebra section of the projection determines a framed map from the
trivial square-zero extension: a pair `(s, m)` maps to the section of `s` plus
the kernel element framed by `m`. The canonical action on the kernel and its
square-zero multiplication give the hypotheses of `TrivSqZeroExt.lift` over
the ground ring. Bijectivity of framed maps then gives an algebra isomorphism.

Thus a framed extension is equivalent to the split extension exactly when its
projection admits an algebra section. No algebra structure of the base on the
extending algebra is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S}

/-- The inverse kernel framing, followed by inclusion in the extending algebra,
is linear over the ground ring with its action restricted through the base. -/
def framingInclusion (e : FramedSquareZeroExtension S M) :
    letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
    M.carrier →ₗ[k] ↥e.E := by
  letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
  letI := e.kerMod
  refine
    { toFun := fun m => (e.kerIso.symm m).val
      map_add' := fun m n => congrArg Subtype.val (e.kerIso.symm.map_add m n)
      map_smul' := ?_ }
  intro a m
  change (e.kerIso.symm (algebraMap k ↥S a • m)).val =
    a • (e.kerIso.symm m).val
  rw [e.kerIso.symm.map_smul, Algebra.smul_def]
  exact e.smul_eq_lift_mul (algebraMap k ↥S a) (e.kerIso.symm m)
    (algebraMap k ↥e.E a) (e.proj.hom.commutes a)

/-- The framing inclusion sends a coefficient to its specified kernel element. -/
@[simp]
theorem framingInclusion_apply (e : FramedSquareZeroExtension S M) (m : M.carrier) :
    e.framingInclusion m = (e.kerIso.symm m).val := rfl

/-- Products of any two values of the framing inclusion vanish. -/
theorem framingInclusion_mul (e : FramedSquareZeroExtension S M) (m n : M.carrier) :
    e.framingInclusion m * e.framingInclusion n = 0 := by
  have h := Ideal.mul_mem_mul (e.kerIso.symm m).property (e.kerIso.symm n).property
  rw [e.sqZero] at h
  exact Ideal.mem_bot.mp h

/-- Evaluation of the section equation at a base element. -/
theorem proj_section_apply (e : FramedSquareZeroExtension S M)
    (σ : S ⟶ e.E) (hσ : σ ≫ e.proj = 𝟙 S) (s : ↥S) :
    e.proj.hom (σ.hom s) = s := by
  simpa using congrArg (fun f : S ⟶ S => f.hom s) hσ

/-- Scaling a coefficient by a base element is multiplication by its section. -/
theorem framingInclusion_smul (e : FramedSquareZeroExtension S M)
    (σ : S ⟶ e.E) (hσ : σ ≫ e.proj = 𝟙 S) (s : ↥S) (m : M.carrier) :
    e.framingInclusion (s • m) = σ.hom s * e.framingInclusion m := by
  letI := e.kerMod
  change (e.kerIso.symm (s • m)).val = σ.hom s * (e.kerIso.symm m).val
  rw [e.kerIso.symm.map_smul]
  exact e.smul_eq_lift_mul s (e.kerIso.symm m) (σ.hom s)
    (e.proj_section_apply σ hσ s)

/-- An algebra section defines the framed algebra map
`(s, m) ↦ σ(s) + kerIso.symm(m)` from the split extension. -/
def splittingHom (e : FramedSquareZeroExtension S M)
    (σ : S ⟶ e.E) (hσ : σ ≫ e.proj = 𝟙 S) : Hom (split S M) e := by
  letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
  letI : IsScalarTower k ↥S M.carrier :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (↥S)ᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S M.carrier := ⟨fun _ _ => rfl⟩
  let f : TrivSqZeroExt ↥S M.carrier →ₐ[k] ↥e.E :=
    TrivSqZeroExt.lift σ.hom e.framingInclusion e.framingInclusion_mul
      (e.framingInclusion_smul σ hσ) (fun s m => by
        change e.framingInclusion (s • m) = e.framingInclusion m * σ.hom s
        rw [e.framingInclusion_smul σ hσ, mul_comm])
  refine
    { hom := CommAlgCat.ofHom f
      comm := ?_
      frame := ?_ }
  · ext x
    change e.proj.hom (σ.hom x.fst + (e.kerIso.symm x.snd).val) = x.fst
    have hker : e.proj.hom (e.kerIso.symm x.snd).val = 0 :=
      RingHom.mem_ker.mp (e.ker_eq ▸ (e.kerIso.symm x.snd).property)
    rw [map_add, e.proj_section_apply σ hσ, hker, add_zero]
  · intro x hx
    let y : TrivSqZeroExt ↥S M.carrier := x.val
    have hy : y ∈ TrivSqZeroExt.kerIdeal ↥S M.carrier := x.property
    have hx0 : y.fst = 0 := RingHom.mem_ker.mp hy
    change e.kerIso
      ⟨σ.hom y.fst + (e.kerIso.symm y.snd).val, hx⟩ = y.snd
    have hval : σ.hom y.fst + (e.kerIso.symm y.snd).val =
        (e.kerIso.symm y.snd).val := by
      rw [hx0, map_zero, zero_add]
    have hkernel :
        (⟨σ.hom y.fst + (e.kerIso.symm y.snd).val, hx⟩ : e.ker) =
          e.kerIso.symm y.snd := Subtype.ext hval
    rw [hkernel, e.kerIso.apply_symm_apply]

/-- The algebra map associated to a section has the specified pair formula. -/
@[simp]
theorem splittingHom_hom_apply (e : FramedSquareZeroExtension S M)
    (σ : S ⟶ e.E) (hσ : σ ≫ e.proj = 𝟙 S) (x : (split S M).E) :
    (e.splittingHom σ hσ).hom x =
      σ.hom x.fst + (e.kerIso.symm x.snd).val := rfl

/-- The framed map carries the canonical split section to the specified section. -/
theorem splitSection_splittingHom (e : FramedSquareZeroExtension S M)
    (σ : S ⟶ e.E) (hσ : σ ≫ e.proj = 𝟙 S) :
    splitSection S M ≫ (e.splittingHom σ hσ).hom = σ := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro s
  change σ.hom s + (e.kerIso.symm (0 : M.carrier)).val = σ.hom s
  have hzero : (e.kerIso.symm (0 : M.carrier)).val = 0 :=
    congrArg Subtype.val e.kerIso.symm.map_zero
  rw [hzero, add_zero]

/-- The algebra isomorphism from the split extension determined by a section. -/
def splittingIso (e : FramedSquareZeroExtension S M)
    (σ : S ⟶ e.E) (hσ : σ ≫ e.proj = 𝟙 S) : (split S M).E ≅ e.E :=
  (e.splittingHom σ hσ).iso

/-- The splitting isomorphism retains the original section and inverse framing. -/
@[simp]
theorem splittingIso_hom_apply (e : FramedSquareZeroExtension S M)
    (σ : S ⟶ e.E) (hσ : σ ≫ e.proj = 𝟙 S) (x : (split S M).E) :
    (e.splittingIso σ hσ).hom x =
      σ.hom x.fst + (e.kerIso.symm x.snd).val := by
  rw [splittingIso, Hom.iso_hom, splittingHom_hom_apply]

/-- A genuine algebra section makes the framed extension equivalent to the split one. -/
theorem equiv_split_of_section (e : FramedSquareZeroExtension S M)
    (σ : S ⟶ e.E) (hσ : σ ≫ e.proj = 𝟙 S) : e.Equiv (split S M) :=
  (e.splittingHom σ hσ).inv.equiv

/-- Equivalence to the split framed extension is equivalent to an algebra section
of the projection. The section in the reverse direction is transported through
the inverse extending-algebra isomorphism. -/
theorem equiv_split_iff_exists_section (e : FramedSquareZeroExtension S M) :
    e.Equiv (split S M) ↔ ∃ σ : S ⟶ e.E, σ ≫ e.proj = 𝟙 S := by
  constructor
  · rintro ⟨φ, hφ, _⟩
    have hinv : φ.inv ≫ e.proj = (split S M).proj := by
      rw [← hφ, ← Category.assoc, φ.inv_hom_id, Category.id_comp]
    refine ⟨splitSection S M ≫ φ.inv, ?_⟩
    rw [Category.assoc, hinv, split_section]
  · rintro ⟨σ, hσ⟩
    exact e.equiv_split_of_section σ hσ

/-- The extension class is the split class exactly when its projection admits
a genuine ground-ring algebra section. -/
theorem class_eq_split_iff_exists_section (e : FramedSquareZeroExtension S M) :
    (Quotient.mk' e : Exalcomm S M) = Quotient.mk' (split S M) ↔
      ∃ σ : S ⟶ e.E, σ ≫ e.proj = 𝟙 S := by
  constructor
  · intro h
    exact e.equiv_split_iff_exists_section.mp (Quotient.exact h)
  · rintro ⟨σ, hσ⟩
    exact Quotient.sound (e.equiv_split_of_section σ hσ)

end CommAlgCat.FramedSquareZeroExtension
