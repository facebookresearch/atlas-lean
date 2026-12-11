/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.DirectedFigure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel

/-!
# Tests for directed figures and decipherable directed figure codes

Two letters written left to right catenate to their two-letter word, so the set of the two
letters and the word is not a numerically decipherable code. A one-letter figure whose start and
end points coincide cannot be catenated with itself, so the set of that figure alone is a uniquely
decipherable code (Example 3 of the source). Translating a figure does not change its class. The
translation vectors `(1, 2)`, `(1, -2)` and `(-2, 0)` give a two-sided set, and the first two a
one-sided one (Example 5 of the source).
-/

namespace Cslib.DirectedFigureTests

open DirectedFigure

/-- The figure with the single point `q` labelled `a`, start point `s` and end point `e`. -/
def single (a : Fin 3) (q s e : ℤ × ℤ) : DirectedFigure (Fin 3) where
  label p := if p = q then some a else none
  domain := {q}
  mem_domain_iff p := by by_cases h : p = q <;> simp [h]
  startPoint := s
  endPoint := e
  domain_nonempty_or := Or.inl (Finset.singleton_nonempty q)

/-- The word `ab` on the horizontal line: `a` at `(0, 0)`, `b` at `(1, 0)`, start point `(0, 0)`
and end point `(2, 0)`. -/
def word (a b : Fin 3) : DirectedFigure (Fin 3) where
  label p := if p = 0 then some a else if p = (1, 0) then some b else none
  domain := {0, (1, 0)}
  mem_domain_iff p := by
    by_cases h0 : p = 0
    · simp [h0]
    · by_cases h1 : p = (1, 0) <;> simp [h0, h1]
  startPoint := 0
  endPoint := (2, 0)
  domain_nonempty_or := Or.inl (Finset.insert_nonempty _ _)

/-- A letter written left to right, with translation vector `(1, 0)`. -/
abbrev letter (a : Fin 3) : DirectedFigure (Fin 3) := single a 0 0 (1, 0)

/-! ### Catenation -/

/-- Two letters catenate to their word. -/
theorem cat_letter_letter (a b : Fin 3) : cat (letter a) (letter b) = some (word a b) := by
  rw [cat, ite_eq_left (by simp [single, Prod.ext_iff])]
  congr 1
  refine DirectedFigure.ext (funext fun p => ?_) ?_ rfl ?_
  · obtain ⟨i, j⟩ := p
    simp only [single, word, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero, sub_zero]
    split_ifs <;> simp_all
    omega
  · ext p
    simp [single, word]
  · simp [single, word, Prod.ext_iff]

/-- A one-letter figure whose start and end points coincide does not catenate with itself. -/
example (a : Fin 3) : cat (single a 0 0 0) (single a 0 0 0) = none := by
  rw [cat, ite_eq_right (by simp [single])]

example (a b : Fin 3) : catList [letter a, letter b] = some (word a b) := by
  simp [catList, cat_letter_letter]

/-! ### Equality up to translation -/

example (a : Fin 3) :
    (⟦letter a⟧ : UpToTranslation (Fin 3)) = ⟦single a (3, 4) (3, 4) (4, 4)⟧ := by
  refine Quotient.sound ⟨(3, 4), fun p => ?_, rfl, rfl⟩
  by_cases h : p = 0 <;> simp [single, h]

example (a : Fin 3) :
    UpToTranslation.translationVector (⟦letter a⟧ : UpToTranslation (Fin 3)) = (1, 0) := by
  simp [UpToTranslation.translationVector, translationVector, single]

/-! ### Codes -/

open Classical in
/-- The two letters and their word do not form a numerically decipherable code: the word is one
figure and the catenation of two. -/
example (a b : Fin 3) :
    ¬ IsNDCode ({⟦letter a⟧, ⟦letter b⟧, ⟦word a b⟧} : Finset (UpToTranslation (Fin 3))) := by
  rintro ⟨-, h⟩
  have := h [letter a, letter b] [word a b]
    ⟨by simp, by simp, by simp, by simp, word a b, word a b,
      by simp [catList, cat_letter_letter], rfl, rfl⟩
  simp at this

/-- The figures equal to a given figure up to translation are its translates. -/
theorem exists_isTranslate {x y : DirectedFigure (Fin 3)}
    (h : (⟦x⟧ : UpToTranslation (Fin 3)) = ⟦y⟧) : ∃ u, IsTranslate u x y :=
  Quotient.exact h

/-- A catenation keeps the start point and the domain of its first figure. -/
theorem cat_eq_some {x y z : DirectedFigure (Fin 3)} (h : cat x y = some z) :
    z.startPoint = x.startPoint ∧ x.domain ⊆ z.domain := by
  unfold cat at h
  split_ifs at h
  cases h
  exact ⟨rfl, Finset.subset_union_left⟩

/-- A catenation of a sequence keeps the start point and the domain of its first figure. -/
theorem catList_cons_eq_some {x : DirectedFigure (Fin 3)} :
    ∀ {xs : List (DirectedFigure (Fin 3))} {g : DirectedFigure (Fin 3)},
      catList (x :: xs) = some g → g.startPoint = x.startPoint ∧ x.domain ⊆ g.domain
  | [], g, h => by
    cases h
    exact ⟨rfl, subset_rfl⟩
  | y :: ys, g, h => by
    obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp h
    exact cat_eq_some hk

/-- Two figures equal to `single a 0 0 0` up to translation never catenate, whatever follows. -/
theorem catList_dot_dot_eq_none (a : Fin 3) {x₁ x₂ : DirectedFigure (Fin 3)}
    (h₁ : (⟦x₁⟧ : UpToTranslation (Fin 3)) = ⟦single a 0 0 0⟧)
    (h₂ : (⟦x₂⟧ : UpToTranslation (Fin 3)) = ⟦single a 0 0 0⟧)
    (rest : List (DirectedFigure (Fin 3))) :
    catList (x₁ :: x₂ :: rest) = none := by
  obtain ⟨u₁, hl₁, hs₁, he₁⟩ := exists_isTranslate h₁
  obtain ⟨u₂, hl₂, hs₂, he₂⟩ := exists_isTranslate h₂
  show (catList (x₂ :: rest)).bind (cat x₁) = none
  rw [Option.bind_eq_none_iff]
  intro g hg
  obtain ⟨hgs, hgd⟩ := catList_cons_eq_some hg
  have hmem : ∀ {x : DirectedFigure (Fin 3)} {u : ℤ × ℤ}, IsTranslate u x (single a 0 0 0) →
      -u ∈ x.domain := fun {x u} ⟨hl, _, _⟩ => by
    rw [x.mem_domain_iff, ← hl (-u)]
    simp [single]
  unfold cat
  rw [ite_eq_right]
  rw [Finset.not_disjoint_iff]
  refine ⟨-u₁, hmem ⟨hl₁, hs₁, he₁⟩, ?_⟩
  rw [Finset.mem_map_equiv, Equiv.addRight_symm_apply]
  have hs₁' : x₁.endPoint = -u₁ := by
    have : (0 : ℤ × ℤ) = x₁.endPoint + u₁ := by simpa [single] using he₁
    rw [eq_neg_iff_add_eq_zero, ← this]
  have hs₂' : x₂.startPoint = -u₂ := by
    have : (0 : ℤ × ℤ) = x₂.startPoint + u₂ := by simpa [single] using hs₂
    rw [eq_neg_iff_add_eq_zero, ← this]
  apply hgd
  convert hmem ⟨hl₂, hs₂, he₂⟩ using 1
  simp only [hgs, hs₁', hs₂']
  abel

open Classical in
/-- **Example 3 of the source.** The set of a one-letter figure whose start and end points
coincide is a uniquely decipherable code: no two of its figures catenate. -/
example (a : Fin 3) : IsUDCode ({⟦single a 0 0 0⟧} : Finset (UpToTranslation (Fin 3))) := by
  refine ⟨⟨Finset.singleton_nonempty _, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨u, hl, -, -⟩ := exists_isTranslate (Finset.mem_singleton.mp hx)
    refine ⟨-u, ?_⟩
    rw [x.mem_domain_iff, ← hl (-u)]
    simp [single]
  · rintro xs ys ⟨hxs, hys, hX, hY, f, g, hf, hg, -⟩
    have key : ∀ zs : List (DirectedFigure (Fin 3)), zs ≠ [] →
        (∀ z ∈ zs, (⟦z⟧ : UpToTranslation (Fin 3)) ∈
          ({⟦single a 0 0 0⟧} : Finset (UpToTranslation (Fin 3)))) →
        ∀ f, catList zs = some f → zs.map (fun z => (⟦z⟧ : UpToTranslation (Fin 3))) =
          [⟦single a 0 0 0⟧] := by
      rintro (_ | ⟨z₁, _ | ⟨z₂, rest⟩⟩) hne hZ f hf
      · exact absurd rfl hne
      · simpa using hZ z₁ (by simp)
      · rw [catList_dot_dot_eq_none a (by simpa using hZ z₁ (by simp))
          (by simpa using hZ z₂ (by simp))] at hf
        cases hf
    rw [key xs hxs hX f hf, key ys hys hY g hg]

/-! ### Two-sided and one-sided sets -/

/-- Figures of different translation vectors are different up to translation. -/
theorem ne_of_translationVector_ne {x y : UpToTranslation (Fin 3)}
    (h : UpToTranslation.translationVector x ≠ UpToTranslation.translationVector y) : x ≠ y :=
  fun hxy => h (congrArg UpToTranslation.translationVector hxy)

/-- The translation vector of a one-point figure starting at `(0, 0)` is its end point. -/
theorem tv (a : Fin 3) (e : ℤ × ℤ) :
    UpToTranslation.translationVector (⟦single a 0 0 e⟧ : UpToTranslation (Fin 3)) = e := by
  simp [UpToTranslation.translationVector, translationVector, single]

open Classical in
/-- Every finite nonempty set of classes of single-point figures is a code. -/
private theorem isCode_of_singles {X : Finset (UpToTranslation (Fin 3))} (hX : X.Nonempty)
    (h : ∀ x ∈ X, ∃ a q s e, x = ⟦single a q s e⟧) : IsCode X := by
  refine ⟨hX, fun x hx => ?_⟩
  obtain ⟨a, q, s, e, heq⟩ := h ⟦x⟧ hx
  obtain ⟨u, hl, _, _⟩ := exists_isTranslate heq
  refine ⟨q - u, (x.mem_domain_iff _).mpr ?_⟩
  rw [← hl (q - u), sub_add_cancel]
  simp [single]

open Classical in
/-- **Example 5 of the source.** Translation vectors `(1, 2)`, `(1, -2)` and `(-2, 0)` make a
code two-sided: their sum is `(0, 0)`. -/
example :
    IsTwoSided ({⟦single 0 0 0 (1, 2)⟧, ⟦single 1 0 0 (1, -2)⟧, ⟦single 2 0 0 (-2, 0)⟧} :
      Finset (UpToTranslation (Fin 3))) := by
  refine ⟨isCode_of_singles (Finset.insert_nonempty _ _) ?_,
    fun _ => 1, ⟨_, Finset.mem_insert_self _ _, one_ne_zero⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [tv, one_nsmul]
      rfl
    · exact Finset.notMem_singleton.mpr (ne_of_translationVector_ne (by simp [tv]))
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_translationVector_ne (by simp [tv]), ne_of_translationVector_ne (by simp [tv])⟩

open Classical in
/-- **Example 5 of the source.** Without `(-2, 0)` the code is one-sided. -/
example :
    IsOneSided ({⟦single 0 0 0 (1, 2)⟧, ⟦single 1 0 0 (1, -2)⟧} :
      Finset (UpToTranslation (Fin 3))) := by
  refine ⟨isCode_of_singles (Finset.insert_nonempty _ _) ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩
  · rintro ⟨c, ⟨x, hx, hc⟩, hsum⟩
    rw [Finset.sum_insert (Finset.notMem_singleton.mpr
      (ne_of_translationVector_ne (by simp [tv]))), Finset.sum_singleton, tv, tv] at hsum
    have h1 := congrArg Prod.fst hsum
    simp only [Prod.fst_add, Prod.smul_fst, nsmul_eq_mul, Prod.fst_zero, mul_one] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega

-- Neither the empty set nor a set containing the empty figure is a sided code.
example : ¬ IsOneSided (∅ : Finset (UpToTranslation (Fin 3))) :=
  fun h => Finset.not_nonempty_empty h.1.1

example : ¬ IsTwoSided ({⟦DirectedFigure.empty⟧} : Finset (UpToTranslation (Fin 3))) := by
  intro h
  have hne := h.1.2 DirectedFigure.empty (Finset.mem_singleton_self _)
  simp [DirectedFigure.empty] at hne

end Cslib.DirectedFigureTests
