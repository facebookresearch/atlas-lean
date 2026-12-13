/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovFullDualityTests
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import MathlibExt.Algebra.Homology.SpectralSequence.OppositeMorphismProperties

/-!
# Scalar actions through the full opposite spectral-sequence comparison

The published unbounded-below residue-four input, raw integer representative
and independent reader are retained. Scalar three is read through the actual
full opposite comparison, and the two successive full maps for two and three
give the nonzero residue-two readout of six. The coefficient-two square has
readout zero. Every page and successor equation uses the same full maps.
-/

namespace MathlibExtTest.FinitePostnikovOppositeScalar

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovOpposite
open MathlibExtTest.FinitePostnikovSpectralObjectOpposite
open MathlibExtTest.FinitePostnikovFullDuality

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

@[reassoc]
private lemma full_scalar_square (n : ℕ) :
    nativeFull n ≫ fullIso.hom = fullIso.hom ≫ opFull n := by
  have h := CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso_naturality
    data I (phi n)
  rw [original_full] at h
  exact h

private lemma full_scalar_page_square (n : ℕ) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((nativeFull n).hom r hr).f pq ≫ (fullIso.hom.hom r hr).f pq =
      (fullIso.hom.hom r hr).f pq ≫ ((opFull n).hom r hr).f pq := by
  simpa only [CategoryTheory.SpectralSequence.comp_hom, HomologicalComplex.comp_f] using
    congrArg (fun f : nativeOpSequence ⟶ opSequence => (f.hom r hr).f pq)
      (full_scalar_square n)

private lemma opposite_page_scalar (n : ℕ) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((opFull n).hom r hr).f pq = n • 𝟙 ((opSequence.page r hr).X pq) := by
  change (((full n).hom r hr).f pq).op = _
  simpa only [full_page_scalar, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f,
    CategoryTheory.opHom, op_id] using
      (CategoryTheory.opHom (C := D) (((spectralSequence F A).page r hr).X pq)
        (((spectralSequence F A).page r hr).X pq)).map_nsmul (𝟙 _) n

private lemma native_page_scalar (n : ℕ) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((nativeFull n).hom r hr).f pq = n • 𝟙 ((nativeOpSequence.page r hr).X pq) := by
  apply (cancel_mono
    (CategoryTheory.Abelian.SpectralObject.opSpectralSequencePageXIso data I r hr pq).hom).1
  have h := full_scalar_page_square n r hr pq
  simpa only [fullIso, CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso_hom_f,
    opposite_page_scalar, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id] using h

private def read (φ : nativeOpSequence ⟶ nativeOpSequence) :
    Opposite.op (F.obj M) ⟶ Opposite.op (ModuleCat.of ℤ ℤ) :=
  pageReader.op ≫ (fullIso.inv.hom 2).f (0, 0) ≫ (φ.hom 2).f (0, 0) ≫
    (fullIso.hom.hom 2).f (0, 0) ≫ rawClass.op

private lemma read_original_arrow (n : ℕ) :
    read (nativeFull n) = pageReader.op ≫ ((opFull n).hom 2).f (0, 0) ≫ rawClass.op := by
  have h := full_scalar_page_square n 2 (le_refl _) (0, 0)
  have hh : (fullIso.hom.hom 2).f (0, 0) = pageIso.hom :=
    CategoryTheory.Abelian.SpectralObject.opSpectralSequenceIso_hom_f data I 2 (le_refl _) (0, 0)
  rw [hh] at h
  rw [read, full_inverse_f, hh, reassoc_of% h, Iso.inv_hom_id_assoc]

private lemma read_scalar (n : ℕ) : (read (nativeFull n)).unop.hom 1 = (n : R) := by
  rw [read_original_arrow]
  change pageReader.hom ((((full n).hom 2).f (0, 0)).hom (rawClass.hom 1)) = (n : R)
  rw [rawClass_one]
  exact full_class_read n

private lemma read_ne_zero (n : ℕ) (hn : (n : R) ≠ 0) : read (nativeFull n) ≠ 0 := by
  intro h
  have hx := read_scalar n
  rw [h, unop_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at hx
  exact hn hx.symm

private lemma opposite_composite (m n : ℕ) :
    opFull m ≫ opFull n = opFull (n * m) := by
  change CategoryTheory.SpectralSequence.opMap (full m) ≫
    CategoryTheory.SpectralSequence.opMap (full n) =
      CategoryTheory.SpectralSequence.opMap (full (n * m))
  rw [← CategoryTheory.SpectralSequence.opMap_comp, full_comp]

private lemma native_composite (m n : ℕ) :
    nativeFull m ≫ nativeFull n = nativeFull (n * m) := by
  apply (cancel_mono fullIso.hom).1
  simp only [Category.assoc, full_scalar_square_assoc, full_scalar_square, opposite_composite]

private lemma native_identity : nativeFull 1 = 𝟙 nativeOpSequence := by
  apply (cancel_mono fullIso.hom).1
  rw [full_scalar_square]
  simp only [opFull, full_one, CategoryTheory.SpectralSequence.opMap_id,
    Category.id_comp, Category.comp_id]

private lemma native_successor (n : ℕ) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    homologyMap ((nativeFull n).hom r hr) pq ≫
      (nativeOpSequence.iso r (r + 1) pq rfl hr).hom =
        (nativeOpSequence.iso r (r + 1) pq rfl hr).hom ≫
          ((nativeFull n).hom (r + 1) (by omega)).f pq :=
  (nativeFull n).comm r (r + 1) pq rfl hr

private lemma native_two_not_isIso : ¬ IsIso (nativeFull 2) := by
  intro h
  letI := h
  let e := fullIso.symm ≪≫ asIso (nativeFull 2) ≪≫ fullIso
  have he : e.hom = opFull 2 := by
    apply (cancel_epi fullIso.hom).1
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    exact full_scalar_square 2
  apply op_two_not_isIso
  rw [← he]
  infer_instance

example : (read (nativeFull 3)).unop.hom 1 = (3 : R) := read_scalar 3

example : read (nativeFull 3) ≠ 0 := read_ne_zero 3 (by decide)

example : nativeFull 3 ≠ 𝟙 nativeOpSequence := by
  intro h
  have he : nativeFull 3 = nativeFull 1 := h.trans native_identity.symm
  have hx := congrArg (fun φ => (read φ).unop.hom 1) he
  rw [read_scalar, read_scalar] at hx
  exact (by decide : (3 : R) ≠ 1) hx

example : nativeFull 2 ≫ nativeFull 3 = nativeFull 6 := native_composite 2 3

example : (read (nativeFull 2 ≫ nativeFull 3)).unop.hom 1 = (2 : R) := by
  rw [native_composite, read_scalar]
  decide

example : read (nativeFull 2 ≫ nativeFull 3) ≠ 0 := by
  rw [native_composite]
  exact read_ne_zero 6 (by decide)

example : (read (nativeFull 2 ≫ nativeFull 2)).unop.hom 1 = (0 : R) := by
  rw [native_composite, read_scalar]
  decide

example : (read (𝟙 nativeOpSequence)).unop.hom 1 = (1 : R) := by
  rw [← native_identity]
  exact read_scalar 1

example : (read (nativeFull 0)).unop.hom 1 = (0 : R) := read_scalar 0

example : ¬ IsIso (nativeFull 2) := native_two_not_isIso

example : (nativeFull 3).hom 3 (by decide) = 3 • 𝟙 (nativeOpSequence.page 3 (by decide)) := by
  apply HomologicalComplex.Hom.ext
  funext pq
  simpa only [HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f] using
    native_page_scalar 3 3 (by decide) pq

example : homologyMap ((nativeFull 3).hom 3 (by decide)) (0, 0) ≫
    (nativeOpSequence.iso 3 4 (0, 0)).hom =
      (nativeOpSequence.iso 3 4 (0, 0)).hom ≫ ((nativeFull 3).hom 4 (by decide)).f (0, 0) :=
  native_successor 3 3 (by decide) (0, 0)

example : nativeFull 2 ≫ nativeFull 3 ≫ fullIso.hom = fullIso.hom ≫ opFull 6 := by
  rw [← Category.assoc, native_composite, full_scalar_square]

example : read (nativeFull 2) = fullReadout := rfl

example : read (nativeFull 3) ≠ read (nativeFull 2) := by
  intro h
  have hx := congrArg (fun f => f.unop.hom 1) h
  rw [read_scalar, read_scalar] at hx
  exact (by decide : (3 : R) ≠ 2) hx


/-!
## Full morphism properties and the double-opposite coefficient chain

Scalar two and scalar zero give distinct actual full morphisms with the same
composite after multiplication by two. They witness failure of both categorical
cancellation properties. Scalar three is its own inverse on the residue-four
coefficient functor and hence on the full sequence. The native op/unop round trip
retains these same full maps, successor equations and integer-generator readers.
-/

private lemma full_four_zero_coefficient : full 4 = full 0 := by
  simp only [full, coefficient_four, coefficient, zero_nsmul]

private lemma coefficient_nine_one : coefficient 9 = coefficient 1 := by
  apply NatTrans.ext
  funext N
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (9 : ℕ) • (x : N) = (1 : ℕ) • (x : N)
  simp only [← Nat.cast_smul_eq_nsmul R, show (9 : R) = 1 from by decide,
    Nat.cast_one, one_smul]

private lemma native_four_zero_coefficient : nativeFull 4 = nativeFull 0 := by
  apply (cancel_mono fullIso.hom).1
  rw [full_scalar_square, full_scalar_square]
  simp only [opFull, full_four_zero_coefficient]

private lemma native_nine_one : nativeFull 9 = nativeFull 1 := by
  apply (cancel_mono fullIso.hom).1
  rw [full_scalar_square, full_scalar_square]
  simp only [opFull, full, coefficient_nine_one]

private lemma native_two_square_zero_coefficient :
    nativeFull 2 ≫ nativeFull 2 = nativeFull 0 :=
  (native_composite 2 2).trans native_four_zero_coefficient

private lemma native_zero_two : nativeFull 0 ≫ nativeFull 2 = nativeFull 0 :=
  native_composite 0 2

private lemma native_two_zero : nativeFull 2 ≫ nativeFull 0 = nativeFull 0 :=
  native_composite 2 0

private lemma native_two_ne_zero_coefficient : nativeFull 2 ≠ nativeFull 0 := by
  intro h
  have hx := congrArg (fun φ => (read φ).unop.hom 1) h
  rw [read_scalar, read_scalar] at hx
  exact (by decide : (2 : R) ≠ 0) hx

private lemma native_two_not_mono : ¬ Mono (nativeFull 2) := by
  intro h
  letI := h
  have he : nativeFull 2 ≫ nativeFull 2 = nativeFull 0 ≫ nativeFull 2 :=
    native_two_square_zero_coefficient.trans native_zero_two.symm
  exact native_two_ne_zero_coefficient ((cancel_mono (nativeFull 2)).mp he)

private lemma native_two_not_epi : ¬ Epi (nativeFull 2) := by
  intro h
  letI := h
  have he : nativeFull 2 ≫ nativeFull 2 = nativeFull 2 ≫ nativeFull 0 :=
    native_two_square_zero_coefficient.trans native_two_zero.symm
  exact native_two_ne_zero_coefficient ((cancel_epi (nativeFull 2)).mp he)

private lemma native_three_involution :
    nativeFull 3 ≫ nativeFull 3 = 𝟙 nativeOpSequence :=
  (native_composite 3 3).trans (native_nine_one.trans native_identity)

private instance native_three_isIso : IsIso (nativeFull 3) where
  out := ⟨nativeFull 3, native_three_involution, native_three_involution⟩

private abbrev roundtripSequence := nativeOpSequence.op.unop
private abbrev roundtripIso := CategoryTheory.SpectralSequence.unopOpIso nativeOpSequence
private def roundtripMap (n : ℕ) : roundtripSequence ⟶ roundtripSequence :=
  CategoryTheory.SpectralSequence.unopMap
    (CategoryTheory.SpectralSequence.opMap (nativeFull n))

@[reassoc]
private lemma roundtrip_square (n : ℕ) :
    roundtripMap n ≫ roundtripIso.hom = roundtripIso.hom ≫ nativeFull n :=
  CategoryTheory.SpectralSequence.unopOpIso_naturality (nativeFull n)

private lemma roundtrip_comp_two_three : roundtripMap 2 ≫ roundtripMap 3 = roundtripMap 6 := by
  simp only [roundtripMap, ← CategoryTheory.SpectralSequence.unopMap_comp,
    ← CategoryTheory.SpectralSequence.opMap_comp, native_composite]

private lemma roundtrip_three_involution :
    roundtripMap 3 ≫ roundtripMap 3 = 𝟙 roundtripSequence := by
  simp only [roundtripMap, ← CategoryTheory.SpectralSequence.unopMap_comp,
    ← CategoryTheory.SpectralSequence.opMap_comp, native_three_involution,
    CategoryTheory.SpectralSequence.opMap_id, CategoryTheory.SpectralSequence.unopMap_id]

private def roundtripRead (n : ℕ) :
    Opposite.op (F.obj M) ⟶ Opposite.op (ModuleCat.of ℤ ℤ) :=
  pageReader.op ≫ (fullIso.inv.hom 2).f (0, 0) ≫ (roundtripIso.inv.hom 2).f (0, 0) ≫
    ((roundtripMap n).hom 2).f (0, 0) ≫ (roundtripIso.hom.hom 2).f (0, 0) ≫
      (fullIso.hom.hom 2).f (0, 0) ≫ rawClass.op

private lemma roundtripRead_original (n : ℕ) : roundtripRead n = read (nativeFull n) := by
  simp only [roundtripRead, roundtripIso, CategoryTheory.SpectralSequence.unopOpIso,
    roundtripMap, CategoryTheory.SpectralSequence.unopMap_hom_f,
    CategoryTheory.SpectralSequence.opMap_hom_f, Quiver.Hom.unop_op,
    HomologicalComplex.id_f, Category.id_comp, Category.comp_id, read]

private lemma roundtripRead_scalar (n : ℕ) : (roundtripRead n).unop.hom 1 = (n : R) := by
  rw [roundtripRead_original]
  exact read_scalar n

private lemma roundtripRead_ne_zero (n : ℕ) (hn : (n : R) ≠ 0) : roundtripRead n ≠ 0 := by
  rw [roundtripRead_original]
  exact read_ne_zero n hn

private lemma roundtrip_successor (n : ℕ) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    homologyMap ((roundtripMap n).hom r hr) pq ≫
        (roundtripSequence.iso r (r + 1) pq rfl hr).hom =
      (roundtripSequence.iso r (r + 1) pq rfl hr).hom ≫
        ((roundtripMap n).hom (r + 1) (by omega)).f pq :=
  (roundtripMap n).comm r (r + 1) pq rfl hr

example : ¬ Mono (nativeFull 2) := native_two_not_mono

example : ¬ Epi (nativeFull 2) := native_two_not_epi

example : ¬ IsIso (nativeFull 2) := native_two_not_isIso

example : IsIso (nativeFull 3) := inferInstance

example : Mono (nativeFull 3) := inferInstance

example : Epi (nativeFull 3) := inferInstance

example : nativeFull 2 ≫ nativeFull 2 = nativeFull 0 := native_two_square_zero_coefficient

example : nativeFull 3 ≫ nativeFull 3 = 𝟙 nativeOpSequence := native_three_involution

example : (read (nativeFull 3 ≫ nativeFull 3)).unop.hom 1 = (1 : R) := by
  rw [native_three_involution, ← native_identity]
  exact read_scalar 1

example : (roundtripRead 3).unop.hom 1 = (3 : R) := roundtripRead_scalar 3

example : roundtripRead 3 ≠ 0 := roundtripRead_ne_zero 3 (by decide)

example : roundtripRead 3 ≠ roundtripRead 1 := by
  intro h
  have hx := congrArg (fun φ => φ.unop.hom 1) h
  rw [roundtripRead_scalar, roundtripRead_scalar] at hx
  exact (by decide : (3 : R) ≠ 1) hx

example : roundtripMap 2 ≫ roundtripMap 3 = roundtripMap 6 := roundtrip_comp_two_three

example : roundtripMap 3 ≫ roundtripMap 3 = 𝟙 roundtripSequence := roundtrip_three_involution

example : (roundtripRead 6).unop.hom 1 = (2 : R) := by
  rw [roundtripRead_scalar]
  decide

example : roundtripMap 2 ≫ roundtripMap 3 ≫ roundtripIso.hom =
    roundtripIso.hom ≫ nativeFull 6 := by
  rw [← Category.assoc, roundtrip_comp_two_three, roundtrip_square]

example : homologyMap ((roundtripMap 3).hom 3 (by decide)) (0, 0) ≫
    (roundtripSequence.iso 3 4 (0, 0)).hom =
      (roundtripSequence.iso 3 4 (0, 0)).hom ≫ ((roundtripMap 3).hom 4 (by decide)).f (0, 0) :=
  roundtrip_successor 3 3 (by decide) (0, 0)


/-! The existing noninvertible full map tests each new opposite reflection law. -/

example : ¬ Epi (CategoryTheory.SpectralSequence.opMap (nativeFull 2)) := by
  intro h
  exact native_two_not_mono ((CategoryTheory.SpectralSequence.epi_opMap_iff (nativeFull 2)).mp h)

example : ¬ Mono (CategoryTheory.SpectralSequence.opMap (nativeFull 2)) := by
  intro h
  exact native_two_not_epi ((CategoryTheory.SpectralSequence.mono_opMap_iff (nativeFull 2)).mp h)

example : ¬ Mono (CategoryTheory.SpectralSequence.unopMap
    (CategoryTheory.SpectralSequence.opMap (nativeFull 2))) := by
  intro h
  exact native_two_not_mono
    ((CategoryTheory.SpectralSequence.mono_unop_opMap_iff (nativeFull 2)).mp h)

example : ¬ IsIso (CategoryTheory.SpectralSequence.unopMap
    (CategoryTheory.SpectralSequence.opMap (nativeFull 2))) := by
  intro h
  exact native_two_not_isIso
    ((CategoryTheory.SpectralSequence.isIso_unop_opMap_iff (nativeFull 2)).mp h)

end

end MathlibExtTest.FinitePostnikovOppositeScalar
