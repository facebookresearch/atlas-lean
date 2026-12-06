/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourAugmentationFiltration
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Dropping vertex zero sends the displacement of an edge to the difference of vertices two
and one. Evaluation on `(0, ε, 0)` over the integers detects the negative sign after
truncation. Over `ZMod 2`, a nonzero mixed product survives order two but not order one.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourAugmentationFiltrationTest

section Abstract

variable {R ι : Type*} [CommRing R]

example {K L : SimplexCategory} (θ : K ⟶ L) (n : ℕ) {x : CoordinateRing R K.len ι}
    (hx : x ∈ RingHom.ker (augmentation R K.len ι).toRingHom ^ n) :
    reindex R θ x ∈ RingHom.ker (augmentation R L.len ι).toRingHom ^ n :=
  map_ker_augmentation_pow_le (ι := ι) R θ n (Ideal.mem_map_of_mem _ hx)

example (order : ℕ) {K L M : SimplexCategory} (θ : K ⟶ L) (φ : L ⟶ M)
    (q : TruncatedCoordinateRing R ι order K) :
    truncatedReindex R order (θ ≫ φ) q =
      truncatedReindex R order φ (truncatedReindex R order θ q) :=
  AlgHom.congr_fun (truncatedReindex_comp R order θ φ) q

example (order : ℕ) {K L : SimplexCategory} (θ : K ⟶ L) :
    (cosimplicial R ι).map θ ≫ (truncationNatTrans R ι order).app L =
      (truncationNatTrans R ι order).app K ≫ (truncatedCosimplicial R ι order).map θ :=
  (truncationNatTrans R ι order).naturality θ

end Abstract

private abbrev dropZero : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 0

private def intTriangle : Fin 3 → Fin 1 → DualNumber ℤ :=
  fun v _ ↦ ![0, DualNumber.eps, 0] v

private theorem intTriangle_isBased : IsBasedPairwise intTriangle := by
  refine isBasedPairwise_iff.mpr ⟨by simp [intTriangle], ?_, ?_⟩
  · intro b i j
    fin_cases b <;> simp [intTriangle]
  · intro b c h i j
    have hb : b = 0 := by omega
    have hc : c = 1 := by omega
    subst b
    subst c
    simp [intTriangle]

private def intReadout : TruncatedCoordinateRing ℤ (Fin 1) 2 ⦋2⦌ →ₐ[ℤ] DualNumber ℤ :=
  Ideal.Quotient.liftₐ _ (lift (R := ℤ) intTriangle_isBased) (fun x hx ↦ by
    have hb := ker_augmentation_pow_eq_bot ℤ 2 (Fin 1)
    change x ∈ RingHom.ker (augmentation ℤ 2 (Fin 1)).toRingHom ^ 3 at hx
    rw [hb] at hx
    rw [Ideal.mem_bot.mp hx, map_zero])

private def intFace : TruncatedCoordinateRing ℤ (Fin 1) 2 ⦋2⦌ :=
  (truncatedCosimplicial ℤ (Fin 1) 2).map dropZero
    (truncation ℤ (Fin 1) 2 ⦋1⦌ (coord ℤ (0 : Fin 1) (0 : Fin 1)))

private theorem intFace_eval : intReadout intFace = -DualNumber.eps := by
  change intReadout (truncatedReindex ℤ 2 dropZero _) = _
  rw [truncatedReindex_coord, map_sub]
  change lift (R := ℤ) intTriangle_isBased (coord ℤ (1 : Fin 2) (0 : Fin 1)) -
    lift (R := ℤ) intTriangle_isBased (coord ℤ (0 : Fin 2) (0 : Fin 1)) = _
  rw [lift_coord, lift_coord]
  simp [intTriangle]

example : intReadout intFace ≠ DualNumber.eps := by
  rw [intFace_eval]
  intro h
  have hs := congrArg TrivSqZeroExt.snd h
  norm_num at hs

private abbrev F := ZMod 2
private abbrev DoubleDual := DualNumber (DualNumber F)
private abbrev inner : DoubleDual := TrivSqZeroExt.inl (DualNumber.eps : DualNumber F)
private abbrev outer : DoubleDual := DualNumber.eps

private theorem inner_mul_inner : inner * inner = 0 := by
  apply TrivSqZeroExt.ext <;> simp

private def charTwoTriangle : Fin 3 → Fin 1 → DoubleDual := fun v _ ↦ ![0, inner, outer] v

private theorem charTwoTriangle_isBased : IsBasedPairwise charTwoTriangle := by
  refine isBasedPairwise_iff.mpr ⟨by simp [charTwoTriangle], ?_, ?_⟩
  · intro b i j
    fin_cases b <;> simp [charTwoTriangle, inner_mul_inner]
  · intro b c h i j
    have hb : b = 0 := by omega
    have hc : c = 1 := by omega
    subst b
    subst c
    change inner * outer + inner * outer = 0
    rw [← two_mul, show (2 : DoubleDual) = 0 from rfl, zero_mul]

private def mixed : CoordinateRing F 2 (Fin 1) :=
  coord F (0 : Fin 2) (0 : Fin 1) * coord F (1 : Fin 2) (0 : Fin 1)

example : truncation F (Fin 1) 1 ⦋2⦌ mixed = 0 := by
  have hmem : mixed ∈ RingHom.ker (augmentation F 2 (Fin 1)).toRingHom ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr (augmentation_coord F 2 (Fin 1) 0 0))
      (RingHom.mem_ker.mpr (augmentation_coord F 2 (Fin 1) 1 0))
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

example : truncation F (Fin 1) 2 ⦋2⦌ mixed ≠ 0 := by
  intro h
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h
  change mixed ∈ RingHom.ker (augmentation F 2 (Fin 1)).toRingHom ^ 3 at hmem
  rw [ker_augmentation_pow_eq_bot] at hmem
  have hzero := Ideal.mem_bot.mp hmem
  have hproduct : inner * outer = 0 := by
    simpa [mixed, charTwoTriangle] using congrArg (lift (R := F) charTwoTriangle_isBased) hzero
  simpa using congrArg (fun x : DoubleDual ↦ x.snd.snd) hproduct

end PairwiseNeighbourAugmentationFiltrationTest
