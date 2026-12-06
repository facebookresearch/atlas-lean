/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.Quotient.HigherOrderTupleLiftTranslation

/-!
# Maps of higher-word lift fibers

A ring map carrying one ideal into another maps the joint lifts and their directions
coordinatewise. The direction map commutes with the replacement sum for each word, including
all occurrences of repeated labels. For square-zero ideals, this gives naturality of both
addition at the base lift and subtraction of the base lift.
-/

@[expose] public section

open scoped BigOperators

namespace Ideal.Quotient

variable {A B ι : Type*} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}
  (f : A →+* B) (hf : I ≤ J.comap f)

/-- Apply the ring map to each coordinate of a joint lift. -/
def mapWordZeroLift {k : ℕ} {q : ι → A ⧸ I} (b : WordZeroLift k I q) :
    WordZeroLift k J (fun i ↦ Ideal.quotientMap J f hf (q i)) :=
  ⟨fun i ↦ f (b.1 i), fun i ↦ by
    rw [← Ideal.quotientMap_mk, b.2.1 i],
    fun w ↦ by rw [← map_prod, b.2.2 w, map_zero]⟩

/-- The mapped lift has the entrywise images of the original representatives. -/
@[simp]
theorem mapWordZeroLift_apply {k : ℕ} {q : ι → A ⧸ I} (b : WordZeroLift k I q) (i : ι) :
    (mapWordZeroLift f hf b).1 i = f (b.1 i) := rfl

/-- Apply the ring map to a tuple of elements in the source ideal. -/
def mapWordCorrections : (ι → I) →+ (ι → J) where
  toFun t i := ⟨f (t i), hf (t i).property⟩
  map_zero' := funext fun _ ↦ Subtype.ext (map_zero f)
  map_add' s t := funext fun i ↦ Subtype.ext (map_add f (s i : A) (t i : A))

/-- The image of a direction uses the literal ring map in each entry. -/
@[simp]
theorem mapWordCorrections_apply (t : ι → I) (i : ι) :
    (mapWordCorrections f hf t i : B) = f (t i) := rfl

/-- The ring map intertwines the single-position replacement sums. -/
theorem map_wordCorrection {n : ℕ} (b : ι → A) (t : ι → I) (w : Fin n → ι) :
    f (wordCorrection b t w) = wordCorrection (fun i ↦ f (b i)) (mapWordCorrections f hf t) w := by
  simp only [wordCorrection, map_sum, map_mul, map_prod, mapWordCorrections_apply]

/-- The additive map on corrections restricts to the native word-correction kernels. -/
def mapWordZeroDirections (k : ℕ) (b : ι → A) :
    (wordCorrectionAddHom k I b).ker →+ (wordCorrectionAddHom k J (fun i ↦ f (b i))).ker where
  toFun t := ⟨mapWordCorrections f hf t.1, by
    change wordCorrectionAddHom k J (fun i ↦ f (b i)) (mapWordCorrections f hf t.1) = 0
    funext w
    have ht : wordCorrectionAddHom k I b t.1 = 0 := t.property
    have hc : wordCorrection b t.1 w = 0 := congrFun ht w
    rw [wordCorrectionAddHom_apply, ← map_wordCorrection f hf, hc, map_zero, Pi.zero_apply]⟩
  map_zero' := Subtype.ext (map_zero (mapWordCorrections f hf))
  map_add' s t := Subtype.ext (map_add (mapWordCorrections f hf) s.1 t.1)

/-- On the kernel the coordinate formula is unchanged. -/
@[simp]
theorem mapWordZeroDirections_apply (k : ℕ) (b : ι → A)
    (t : (wordCorrectionAddHom k I b).ker) (i : ι) :
    ((mapWordZeroDirections f hf k b t).1 i : B) = f (t.1 i) := rfl

variable {k : ℕ} {q : ι → A ⧸ I} (hI : I ^ 2 = ⊥) (hJ : J ^ 2 = ⊥)

/-- Mapping a translated lift equals translation of the mapped base by the mapped direction. -/
theorem map_wordZeroLiftTranslation (b : WordZeroLift k I q)
    (t : (wordCorrectionAddHom k I b.1).ker) :
    mapWordZeroLift f hf (wordZeroLiftTranslation hI b t) =
      wordZeroLiftTranslation hJ (mapWordZeroLift f hf b) (mapWordZeroDirections f hf k b.1 t) := by
  apply Subtype.ext
  funext i
  change f (b.1 i + (t.1 i : A)) = f (b.1 i) + f (t.1 i : A)
  exact map_add f _ _

/-- The difference between mapped lifts is the image of their original direction. -/
theorem map_wordZeroLiftTranslation_symm (b c : WordZeroLift k I q) :
    mapWordZeroDirections f hf k b.1 ((wordZeroLiftTranslation hI b).symm c) =
      (wordZeroLiftTranslation hJ (mapWordZeroLift f hf b)).symm (mapWordZeroLift f hf c) := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  simp only [mapWordZeroDirections_apply, wordZeroLiftTranslation_symm_apply,
    mapWordZeroLift_apply, map_sub]

end Ideal.Quotient
