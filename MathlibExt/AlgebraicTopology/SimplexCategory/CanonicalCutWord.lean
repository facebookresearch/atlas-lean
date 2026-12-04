/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplexCategory.EpiDegeneracyWord
public import MathlibExt.AlgebraicTopology.SimplexCategory.RezkSharpDegeneracyCuts
public import MathlibExt.AlgebraicTopology.SimplexCategory.IntervalRepresentation

/-!
# Canonical original cut words respecting the ordered cube recursion

Retaining the final cut extends each original degeneracy position by
`Fin.castSucc`. Discarding that cut prepends the original last degeneracy.
The resulting canonical word represents the original retained-cut quotient
exactly. All original positions, cardinality transports and empty cuts are
retained. This is finite ordinal geometry, with no tensor or model premise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped Simplicial

namespace SimplexCategory.RezkSharpDegeneracy.CanonicalWord

open EpiDegeneracyWord

/-- Extend the original ordinal operator by its new distinct final vertex. -/
def appendLast {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) : ⦋n + 1⦌ ⟶ ⦋k + 1⦌ :=
  SimplexCategory.Hom.mk (IntervalRepresentation.extendTop θ)

theorem appendLast_id (n : ℕ) : appendLast (𝟙 ⦋n⦌) = 𝟙 ⦋n + 1⦌ := by
  apply SimplexCategory.Hom.ext
  exact IntervalRepresentation.extendTop_id

theorem appendLast_comp {n k l : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) (ψ : ⦋k⦌ ⟶ ⦋l⦌) :
    appendLast (θ ≫ ψ) = appendLast θ ≫ appendLast ψ := by
  apply SimplexCategory.Hom.ext
  exact IntervalRepresentation.extendTop_comp θ ψ

/-- The extension retains the same original degeneracy position. -/
theorem appendLast_sigma {n : ℕ} (i : Fin (n + 1)) :
    appendLast (σ i) = σ i.castSucc := by
  apply SimplexCategory.Hom.ext
  exact IntervalRepresentation.extendTop_sigma i

/-- Extend every actual word position while retaining the new last cut. -/
def extendWord : {n k : ℕ} → EpiDegeneracyWord n k → EpiDegeneracyWord (n + 1) (k + 1)
  | _, _, .nil n => .nil (n + 1)
  | _, _, .cons i tail => .cons i.castSucc (extendWord tail)

/-- The extended word is the extension of its full original ordinal map. -/
theorem extendWord_toSimplex {n k : ℕ} (w : EpiDegeneracyWord n k) :
    (extendWord w).toSimplex = appendLast w.toSimplex := by
  induction w with
  | nil n => exact (appendLast_id n).symm
  | cons i tail ih =>
      change σ i.castSucc ≫ (extendWord tail).toSimplex = appendLast (σ i ≫ tail.toSimplex)
      rw [ih, appendLast_comp, appendLast_sigma]

/-- Retain an explicit equality of the actual target degrees. -/
def targetCast {n k l : ℕ} (h : k = l) (w : EpiDegeneracyWord n k) :
    EpiDegeneracyWord n l := h ▸ w

/-- Target transport keeps the exact original ordinal map and its codomain cast. -/
theorem targetCast_toSimplex {n k l : ℕ} (h : k = l) (w : EpiDegeneracyWord n k) :
    (targetCast h w).toSimplex = w.toSimplex ≫ eqToHom (congrArg SimplexCategory.mk h) := by
  cases h
  exact (Category.comp_id _).symm

/-- A target-degree transport changes no original retained cut. -/
theorem targetCast_cuts {n k l : ℕ} (h : k = l) (w : EpiDegeneracyWord n k) :
    cutPositions (targetCast h w).toSimplex = cutPositions w.toSimplex := by
  cases h
  rfl

/-- The original nonfinal cuts, with their original `Fin.castSucc` labels. -/
def «prefix» {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  S.preimage Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective n))

/-- Retain the original prefix and discard the new last cut. -/
def lower {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) := S.map Fin.castSuccEmb

/-- Retain the original prefix and the new last cut. -/
def upper {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (lower S)

@[simp] theorem mem_prefix {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ «prefix» S ↔ i.castSucc ∈ S := Finset.mem_preimage

@[simp] theorem mem_lower {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ lower S ↔ i ∈ S := Finset.mem_map' Fin.castSuccEmb

@[simp] theorem last_notMem_lower {n : ℕ} (S : Finset (Fin n)) : Fin.last n ∉ lower S := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last i hi

@[simp] theorem mem_upper {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ upper S ↔ i ∈ S := by
  simp only [upper, Finset.mem_insert, Fin.castSucc_ne_last, false_or, mem_lower]

theorem eq_lower_prefix {n : ℕ} (S : Finset (Fin (n + 1))) (h : Fin.last n ∉ S) :
    S = lower («prefix» S) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp only [h, last_notMem_lower]
  | cast i => simp only [mem_lower, mem_prefix]

theorem eq_upper_prefix {n : ℕ} (S : Finset (Fin (n + 1))) (h : Fin.last n ∈ S) :
    S = upper («prefix» S) := by
  ext i
  cases i using Fin.lastCases with
  | last => simp only [h, upper, Finset.mem_insert_self]
  | cast i => simp only [mem_upper, mem_prefix]

theorem card_lower {n : ℕ} (S : Finset (Fin n)) : (lower S).card = S.card :=
  Finset.card_map _

theorem card_upper {n : ℕ} (S : Finset (Fin n)) : (upper S).card = S.card + 1 := by
  rw [upper, Finset.card_insert_of_notMem (last_notMem_lower S), card_lower]

theorem card_of_last_mem {n : ℕ} (S : Finset (Fin (n + 1))) (h : Fin.last n ∈ S) :
    S.card = («prefix» S).card + 1 :=
  (congrArg Finset.card (eq_upper_prefix S h)).trans (card_upper _)

theorem card_of_last_notMem {n : ℕ} (S : Finset (Fin (n + 1))) (h : Fin.last n ∉ S) :
    S.card = («prefix» S).card :=
  (congrArg Finset.card (eq_lower_prefix S h)).trans (card_lower _)

/-- Appending the final vertex retains all original cuts and the distinct final cut. -/
theorem appendLast_cuts {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) :
    cutPositions (appendLast θ) = upper (cutPositions θ) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
      simp only [cutPositions, Finset.mem_filter, Finset.mem_univ, true_and,
        upper, Finset.mem_insert_self, iff_true]
      change IntervalRepresentation.extendTop θ (Fin.last n).castSucc <
        IntervalRepresentation.extendTop θ (Fin.last (n + 1))
      rw [IntervalRepresentation.extendTop_castSucc, IntervalRepresentation.extendTop_last]
      exact (θ.toOrderHom (Fin.last n)).isLt
  | cast j =>
      simp only [mem_upper, cutPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      change IntervalRepresentation.extendTop θ j.castSucc.castSucc <
          IntervalRepresentation.extendTop θ j.succ.castSucc ↔
        θ.toOrderHom j.castSucc < θ.toOrderHom j.succ
      rw [IntervalRepresentation.extendTop_castSucc, IntervalRepresentation.extendTop_castSucc,
        Fin.castSucc_lt_castSucc_iff]

/-- Prepending the last degeneracy retains the old cuts and discards exactly the final cut. -/
theorem sigmaLast_cuts {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) :
    cutPositions (σ (Fin.last n) ≫ θ) = lower (cutPositions θ) := by
  ext j
  cases j using Fin.lastCases with
  | last =>
      simp only [last_notMem_lower, cutPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      change θ.toOrderHom ((Fin.last n).predAbove (Fin.last n).castSucc) <
          θ.toOrderHom ((Fin.last n).predAbove (Fin.last (n + 1))) ↔ False
      rw [Fin.predAbove_last_castSucc, Fin.predAbove_right_last]
      simp only [lt_self_iff_false]
  | cast j =>
      simp only [mem_lower, cutPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      change θ.toOrderHom ((Fin.last n).predAbove j.castSucc.castSucc) <
          θ.toOrderHom ((Fin.last n).predAbove j.succ.castSucc) ↔
        θ.toOrderHom j.castSucc < θ.toOrderHom j.succ
      rw [Fin.predAbove_last_castSucc, Fin.predAbove_last_castSucc]

/-- The canonical word follows precisely the lower/upper recursion of the
original ordered subset cube and preserves every target cardinality cast. -/
def ofCut : {n : ℕ} → (S : Finset (Fin n)) → EpiDegeneracyWord n S.card
  | 0, S => by
      have hS : S = ∅ := Finset.ext fun i => i.elim0
      cases hS
      exact .nil 0
  | n + 1, S =>
      if h : Fin.last n ∈ S then
        targetCast (card_of_last_mem S h).symm (extendWord (ofCut («prefix» S)))
      else
        targetCast (card_of_last_notMem S h).symm (.cons (Fin.last n) (ofCut («prefix» S)))

/-- The canonical word retains exactly the original cut set, with no new choices. -/
theorem ofCut_cuts {n : ℕ} (S : Finset (Fin n)) :
    cutPositions (ofCut S).toSimplex = S := by
  induction n with
  | zero =>
      ext i
      exact i.elim0
  | succ n ih =>
      by_cases h : Fin.last n ∈ S
      · simp only [ofCut, dite_eq_left h]
        rw [targetCast_cuts, extendWord_toSimplex, appendLast_cuts, ih]
        exact (eq_upper_prefix S h).symm
      · simp only [ofCut, dite_eq_right h]
        rw [targetCast_cuts]
        change cutPositions (σ (Fin.last n) ≫ (ofCut («prefix» S)).toSimplex) = S
        rw [sigmaLast_cuts, ih]
        exact (eq_lower_prefix S h).symm

/-- The canonical word is the original quotient map itself, not just an epi
with the same source/target objects or an isomorphic latching index. -/
theorem ofCut_toSimplex {n : ℕ} (S : Finset (Fin n)) :
    (ofCut S).toSimplex = cutQuotient S := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  apply Fin.ext
  change ((ofCut S).toSimplex.toOrderHom j).val =
    (S.filter (fun k => k.val < j.val)).card
  have h := cutQuotient_cutPositions_values (ofCut S).toSimplex j
  change ((cutPositions (ofCut S).toSimplex).filter (fun k => k.val < j.val)).card =
    ((ofCut S).toSimplex.toOrderHom j).val at h
  rw [ofCut_cuts] at h
  exact h.symm

end SimplexCategory.RezkSharpDegeneracy.CanonicalWord
