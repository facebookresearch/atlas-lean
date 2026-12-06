/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.SquareZeroTupleLift
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.Ring

/-!
# Faithfully flat descent for simultaneous square-zero lifts

For a finite tuple, the mixed correction equations define one linear map on the tuple
of ideal elements. Finite products commute with tensoring, and the extended ideal is the
image of the tensor of the original ideal in the extended ring. Thus a correction over
the extension kills the obstruction in the tensor of the cokernel. Faithful flatness
makes the canonical map to that tensor injective, so the original obstruction vanishes.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Ideal.Quotient

variable {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The linear map of corrections, with one row per ordered pair, including the diagonal. -/
def pairwiseSqZeroCorrectionLinear (I : Ideal A) (a : ι → A) : (ι → I) →ₗ[A] (ι × ι → A) where
  toFun t p := a p.1 * (t p.2 : A) + a p.2 * (t p.1 : A)
  map_add' t s := by
    funext p
    change a p.1 * ((t p.2 : A) + (s p.2 : A)) + a p.2 * ((t p.1 : A) + (s p.1 : A)) = _
    change _ = (a p.1 * (t p.2 : A) + a p.2 * (t p.1 : A)) +
      (a p.1 * (s p.2 : A) + a p.2 * (s p.1 : A))
    ring
  map_smul' r t := by
    funext p
    change a p.1 * (r * (t p.2 : A)) + a p.2 * (r * (t p.1 : A)) =
      r * (a p.1 * (t p.2 : A) + a p.2 * (t p.1 : A))
    ring

/-- At `(i,j)`, the linear map gives the literal mixed correction of that product. -/
@[simp] theorem pairwiseSqZeroCorrectionLinear_apply (I : Ideal A) (a : ι → A)
    (t : ι → I) (i j : ι) :
    pairwiseSqZeroCorrectionLinear I a t (i, j) = a i * (t j : A) + a j * (t i : A) := rfl

namespace SquareZeroTupleDescent

variable (B)

/-- The canonical map of the tensor of an ideal into the extended ring. -/
def idealTensorValue (I : Ideal A) : B ⊗[A] I →ₗ[A] B :=
  ((TensorProduct.lid A B).toLinearMap.comp (I.subtype.rTensor B)).comp
    (TensorProduct.comm A B I).toLinearMap

@[simp] theorem idealTensorValue_tmul (I : Ideal A) (b : B) (t : I) :
    idealTensorValue B I (b ⊗ₜ[A] t) = algebraMap A B (t : A) * b := by
  simp [idealTensorValue, Algebra.smul_def]

/-- Every element of the extended ideal has a preimage in the tensor of the ideal. -/
theorem exists_idealTensorValue_eq (I : Ideal A) (t : I.map (algebraMap A B)) :
    ∃ z, idealTensorValue B I z = (t : B) := by
  have ht : (t : B) ∈
      (LinearMap.range (I.subtype.rTensor B)).map (TensorProduct.lid A B).toLinearMap := by
    rw [Submodule.map_range_rTensor_subtype_lid, Ideal.smul_top_eq_map]
    exact t.property
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := ht
  refine ⟨TensorProduct.comm A I B z, ?_⟩
  simpa [idealTensorValue] using hz

/-- Tensoring a correction gives the mixed correction of the extended representatives. -/
theorem tensor_correction_apply (I : Ideal A) (a : ι → A) [Fintype ι] [DecidableEq ι]
    (z : B ⊗[A] (ι → I)) (i j : ι) :
    TensorProduct.rid A B (TensorProduct.piRight A A B (fun _ : ι × ι ↦ A)
      ((pairwiseSqZeroCorrectionLinear I a).lTensor B z) (i, j)) =
      algebraMap A B (a i) *
        idealTensorValue B I (TensorProduct.piRight A A B (fun _ : ι ↦ I) z j) +
      algebraMap A B (a j) *
        idealTensorValue B I (TensorProduct.piRight A A B (fun _ : ι ↦ I) z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
    simp [LinearMap.lTensor_tmul, Algebra.smul_def, map_add, map_mul]
    ring
  | add s t hs ht =>
    simp only [map_add, Pi.add_apply, hs, ht]
    ring

end SquareZeroTupleDescent

open SquareZeroTupleDescent

/-- A solution of the extended simultaneous correction equations descends to a solution
of the original system for a finite tuple. -/
theorem pairwise_sq_zero_correction_of_faithfullyFlat [Finite ι]
    [Module.FaithfullyFlat A B] (I : Ideal A) (a : ι → A)
    (t : ι → I.map (algebraMap A B))
    (ht : ∀ i j, algebraMap A B (a i) * algebraMap A B (a j) =
      algebraMap A B (a i) * (t j : B) + algebraMap A B (a j) * (t i : B)) :
    ∃ s : ι → I, ∀ i j, a i * a j = a i * (s j : A) + a j * (s i : A) := by
  classical
  let := Fintype.ofFinite ι
  choose z hz using fun i ↦ exists_idealTensorValue_eq B I (t i)
  let m := pairwiseSqZeroCorrectionLinear I a
  let w : ι × ι → A := fun p ↦ a p.1 * a p.2
  let v := (TensorProduct.piRight A A B (fun _ : ι ↦ I)).symm z
  have he : m.lTensor B v = (1 : B) ⊗ₜ[A] w := by
    apply (TensorProduct.piRight A A B (fun _ : ι × ι ↦ A)).injective
    funext p
    obtain ⟨i, j⟩ := p
    apply (TensorProduct.rid A B).injective
    change TensorProduct.rid A B (TensorProduct.piRight A A B (fun _ : ι × ι ↦ A)
        ((pairwiseSqZeroCorrectionLinear I a).lTensor B v) (i, j)) = _
    rw [tensor_correction_apply]
    simp only [v, LinearEquiv.apply_symm_apply, hz, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
    exact (ht i j).symm.trans (map_mul (algebraMap A B) (a i) (a j)).symm
  let q := (LinearMap.range m).mkQ
  have hqm : q.comp m = 0 := by
    apply LinearMap.ext
    intro s
    exact (Submodule.Quotient.mk_eq_zero (p := LinearMap.range m)).mpr ⟨s, rfl⟩
  have hq : (1 : B) ⊗ₜ[A] (q w) = 0 := by
    rw [← LinearMap.lTensor_tmul, ← he, ← LinearMap.lTensor_comp_apply, hqm,
      LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hzq : q w = 0 :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) _ (by simpa using hq)
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero (p := LinearMap.range m)).mp hzq
  exact ⟨s, fun i j ↦ (congrFun hs (i, j)).symm⟩

/-- Joint square-zero liftability of a finite tuple descends from the extended ideal
along a faithfully flat algebra. The conclusion does not choose a descent of the given lift. -/
theorem exists_pairwise_sq_zero_lift_of_faithfullyFlat [Finite ι]
    [Module.FaithfullyFlat A B] {I : Ideal A} (hI : I ^ 2 = ⊥) (x : ι → A ⧸ I)
    (h : ∃ b : ι → B, (∀ i, mk (I.map (algebraMap A B)) (b i) =
      Ideal.quotientMap _ (algebraMap A B) Ideal.le_comap_map (x i)) ∧ ∀ i j, b i * b j = 0) :
    ∃ b : ι → A, (∀ i, mk I (b i) = x i) ∧ ∀ i j, b i * b j = 0 := by
  choose a ha using fun i ↦ (mk_surjective (I := I) (x i))
  have hJ : (I.map (algebraMap A B)) ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  have hx : ∃ b : ι → B,
      (∀ i, mk (I.map (algebraMap A B)) (b i) =
        mk (I.map (algebraMap A B)) (algebraMap A B (a i))) ∧ ∀ i j, b i * b j = 0 := by
    obtain ⟨b, hb, hz⟩ := h
    exact ⟨b, fun i ↦ by rw [hb i, ← ha i, Ideal.quotientMap_mk], hz⟩
  obtain ⟨t, ht⟩ := (exists_pairwise_sq_zero_lift_iff hJ (fun i ↦ algebraMap A B (a i))).mp hx
  obtain ⟨s, hs⟩ := pairwise_sq_zero_correction_of_faithfullyFlat I a t ht
  obtain ⟨b, hb, hzero⟩ := (exists_pairwise_sq_zero_lift_iff hI a).mpr ⟨s, hs⟩
  exact ⟨b, fun i ↦ (hb i).trans (ha i), hzero⟩

end Ideal.Quotient
