/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.FilteredDGPairing.Naturality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# One-step cochain diagrams and their DG pairings

Precompose the native two-object diagram `0 ⟶ K` with the ordered
index map that is zero below weight `w` and one from weight `w` on.
This gives a monomorphic cochain diagram with zero bottom and total `K`.
An original DG pairing of `K,L,M` gives a filtered pairing when the
output weight is the sum of the two input weights.

All products and spectral objects use the existing DG and monomorphic
diagram constructions. Cohomological vanishing of `K` in a degree gives
vanishing of every interval of this one-step diagram in that degree,
by the native zero-cokernel and identity-cokernel comparisons.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.MonoidalCategory CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.OneStep

variable {C : Type u} [Category.{v} C] [Abelian C]

private abbrev twoStage (K : CochainComplex C ℤ) : Fin 2 ⥤ CochainComplex C ℤ :=
  mk₁ (0 : HomologicalComplex.zero ⟶ K)

private def index (w : ℤ) (a : EInt) : Fin 2 := if a < (w : EInt) then 0 else 1

private theorem index_monotone (w : ℤ) : Monotone (index w) := by
  intro a b hab
  by_cases ha : a < (w : EInt)
  · rw [show index w a = 0 by simp only [index, if_pos ha]]
    exact Fin.zero_le _
  · have hb : ¬ b < (w : EInt) := fun h => ha (lt_of_le_of_lt hab h)
    simp only [index, if_neg ha, if_neg hb, le_refl]

private def indexFunctor (w : ℤ) : EInt ⥤ Fin 2 where
  obj := index w
  map f := homOfLE (index_monotone w (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The actual native diagram `0 ⟶ K`, placed at one integer filtration weight. -/
def diagram (K : CochainComplex C ℤ) (w : ℤ) : EInt ⥤ CochainComplex C ℤ :=
  indexFunctor w ⋙ twoStage K

private theorem index_top (w : ℤ) : index w ⊤ = 1 := by
  simp only [index, if_neg (not_lt.mpr (le_top : (w : EInt) ≤ ⊤))]

private theorem index_bot (w : ℤ) : index w ⊥ = 0 := by simp [index]

private theorem index_low (w a : ℤ) (ha : a < w) : index w (a : EInt) = 0 := by
  simp only [index, if_pos (WithBotTop.coe_lt_coe.mpr ha)]

private theorem index_high (w a : ℤ) (ha : w ≤ a) : index w (a : EInt) = 1 := by
  simp only [index, if_neg (not_lt.mpr (WithBotTop.coe_le_coe.mpr ha))]

/-- The total cochain object of a one-step diagram is its original complex. -/
@[simp]
theorem obj_top (K : CochainComplex C ℤ) (w : ℤ) : (diagram K w).obj ⊤ = K := rfl

/-- The bottom cochain object is zero, as an actual cochain object. -/
theorem obj_bot_isZero (K : CochainComplex C ℤ) (w : ℤ) :
    IsZero ((diagram K w).obj ⊥) := by
  simpa only [diagram, Functor.comp_obj, indexFunctor, index_bot] using
    (HomologicalComplex.isZero_zero : IsZero (HomologicalComplex.zero : CochainComplex C ℤ))

/-- The pieces below the stated weight are zero cochain objects. -/
theorem obj_low_isZero (K : CochainComplex C ℤ) (w a : ℤ) (ha : a < w) :
    IsZero ((diagram K w).obj (a : EInt)) := by
  simpa only [diagram, Functor.comp_obj, indexFunctor, index_low w a ha] using
    (HomologicalComplex.isZero_zero : IsZero (HomologicalComplex.zero : CochainComplex C ℤ))

private theorem twoStage_mono (K : CochainComplex C ℤ) {i j : Fin 2} (f : i ⟶ j) :
    Mono ((twoStage K).map f) := by
  fin_cases i <;> fin_cases j
  · exact ⟨fun _ _ _ => HomologicalComplex.isZero_zero.eq_of_tgt _ _⟩
  · exact ⟨fun _ _ _ => HomologicalComplex.isZero_zero.eq_of_tgt _ _⟩
  · exact False.elim (by have h := leOfHom f; omega)
  · rw [show f = 𝟙 (1 : Fin 2) from Subsingleton.elim _ _, Functor.map_id]
    infer_instance

/-- Every arrow of the one-step diagram is a native monomorphic cochain map. -/
theorem map_mono (K : CochainComplex C ℤ) (w : ℤ) {i j : EInt} (f : i ⟶ j) :
    Mono ((diagram K w).map f) :=
  twoStage_mono K ((indexFunctor w).map f)

/-- A cut from the weight onward includes into the total complex by an actual isomorphism. -/
theorem map_high_isIso (K : CochainComplex C ℤ) (w a : ℤ) (ha : w ≤ a) :
    IsIso ((diagram K w).map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))) := by
  let T := indexFunctor w
  let f := homOfLE (show (a : EInt) ≤ ⊤ from le_top)
  have he : T.obj (a : EInt) = T.obj ⊤ := by
    change index w (a : EInt) = index w ⊤
    rw [index_high w a ha, index_top]
  letI : IsIso (T.map f) := by
    rw [show T.map f = eqToHom he from Subsingleton.elim _ _]
    infer_instance
  change IsIso ((twoStage K).map (T.map f))
  infer_instance

/-- An original cochain map acts on the native two-stage diagram and hence on its one-step version. -/
def map {K L : CochainComplex C ℤ} (f : K ⟶ L) (w : ℤ) : diagram K w ⟶ diagram L w :=
  whiskerLeft (indexFunctor w) (homMk₁ (𝟙 HomologicalComplex.zero) f (by simp))

/-- The one-step action on the total object is the original cochain map. -/
@[simp]
theorem map_top {K L : CochainComplex C ℤ} (f : K ⟶ L) (w : ℤ) : (map f w).app ⊤ = f := rfl

private theorem twoStage_interval_isZero (K : CochainComplex C ℤ) (n : ℤ)
    (hK : IsZero (K.homology n)) {i j : Fin 2} (f : i ⟶ j) :
    IsZero ((cokernel ((twoStage K).map f)).homology n) := by
  fin_cases i <;> fin_cases j
  · rw [show f = 𝟙 (0 : Fin 2) from Subsingleton.elim _ _, Functor.map_id]
    exact (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map_isZero
      (isZero_cokernel_of_epi _)
  · change IsZero ((cokernel (0 : HomologicalComplex.zero ⟶ K)).homology n)
    exact IsZero.of_iso hK
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).mapIso cokernelZeroIsoTarget)
  · exact False.elim (by have h := leOfHom f; omega)
  · rw [show f = 𝟙 (1 : Fin 2) from Subsingleton.elim _ _, Functor.map_id]
    exact (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map_isZero
      (isZero_cokernel_of_epi _)

/-- Original cohomological vanishing gives vanishing of every actual interval of the one-step diagram. -/
theorem intervalCohomology_isZero (K : CochainComplex C ℤ) (w n : ℤ)
    (hK : IsZero (K.homology n)) {i j : EInt} (f : i ⟶ j) :
    IsZero (((ofMonicComplexDiagram (diagram K w) (map_mono K w)).H n).obj (mk₁ f)) :=
  twoStage_interval_isZero K n hK ((indexFunctor w).map f)

section Pairings

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- The original DG pairing gives a one-step filtered pairing at additive input/output weights. -/
def ofPairing {K L M : CochainComplex C ℤ} (P : Degreewise K L M) (w w' : ℤ) :
    Filtered (diagram K w) (diagram L w') (diagram M (w + w')) where
  total := P
  filtration a b n m := by
    by_cases ha : a < w
    · have hf : (diagram K w).map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)) = 0 :=
        (obj_low_isZero K w a ha).eq_of_src _ _
      have hf' := HomologicalComplex.congr_hom hf n
      simp only [HomologicalComplex.zero_f] at hf'
      rw [hf', MonoidalPreadditive.zero_tensor, zero_comp]
    · by_cases hb : b < w'
      · have hf : (diagram L w').map (homOfLE (show (b : EInt) ≤ ⊤ from le_top)) = 0 :=
          (obj_low_isZero L w' b hb).eq_of_src _ _
        have hf' := HomologicalComplex.congr_hom hf m
        simp only [HomologicalComplex.zero_f] at hf'
        rw [hf', MonoidalPreadditive.tensor_zero, zero_comp]
      · let f := (diagram M (w + w')).map
          (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))
        letI : IsIso f := map_high_isIso M (w + w') (a + b) (by omega)
        have hπ := HomologicalComplex.congr_hom (cokernel.π_of_epi f) (n + m)
        simp only [HomologicalComplex.zero_f] at hπ
        rw [hπ, comp_zero]

/-- Original DG coefficient compatibility gives compatibility of the one-step filtered pairings. -/
theorem ofPairing_compatible {K L M K' L' M' : CochainComplex C ℤ}
    {P : Degreewise K L M} {Q : Degreewise K' L' M'} {f : K ⟶ K'} {g : L ⟶ L'} {h : M ⟶ M'}
    (hP : P.Compatible Q f g h) (w w' : ℤ) :
    (ofPairing P w w').Compatible (ofPairing Q w w') (map f w) (map g w') (map h (w + w')) := hP

end Pairings
end HomologicalComplex.DGCochainPairing.OneStep
