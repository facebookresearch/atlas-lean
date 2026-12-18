/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryUnionEquivalence

/-!
# Tests for equivalent unions of conjunctive queries with constants

Statement pins. Over a binary relation `R` (relation `0`) and a binary relation `S` (relation
`1`), with the constant `7`:
* `[rC, sX]` and `[sZ, rCZ]` (disjuncts reordered, variables renamed, the constant kept) are
  nonredundant and contained in each other, so the theorem pairs their disjuncts.
* `rC = Q(x) :- R(x, 7)` is contained in `rX = Q(x) :- R(x, y)`, so the redundant union
  `[rC, rX]` and `[rX]` are contained in each other but differ in length: nonredundancy is
  needed. The same pair shows that a union of comparable queries can be equivalent to a single
  query.
* `rX` and `sX` are incomparable, so no query is equivalent to their union.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryUnionEquivalenceTests

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- Pin: equivalent nonredundant unions. -/
theorem length_eq_of_nonredundant_of_ucontained_pin : ∀ {U U' : List Query},
    UContained U U' → UContained U' U →
    (∀ i j : Fin U.length, i ≠ j → ¬ Contained (U.get i) (U.get j)) →
    (∀ i j : Fin U'.length, i ≠ j → ¬ Contained (U'.get i) (U'.get j)) →
    U.length = U'.length ∧
      (∀ q ∈ U, ∃ q' ∈ U', Contained q q' ∧ Contained q' q) ∧
      ∀ q' ∈ U', ∃ q ∈ U, Contained q' q ∧ Contained q q' :=
  length_eq_of_nonredundant_of_ucontained

/-- Pin: unions of incomparable queries. -/
theorem not_uequivalent_of_incomparable_pin : ∀ {q₁ q₂ : Query}, ¬ Contained q₁ q₂ →
    ¬ Contained q₂ q₁ → ∀ q : Query, ¬ (UContained [q] [q₁, q₂] ∧ UContained [q₁, q₂] [q]) :=
  not_uequivalent_of_incomparable

/-- A query whose single atom uses relation `r` is not contained in a query whose single atom
uses a different relation `s`. -/
theorem not_contained_of_rel_ne {P Q : Query} {r s : ℕ} {l l' : List Term}
    (hP : P.body = [(r, l)]) (hQ : Q.body = [(s, l')]) (hrs : s ≠ r) : ¬ Contained P Q := by
  rw [contained_iff_hom]
  rintro ⟨h, -, hbody⟩
  have h₁ := hbody (s, l') (by simp [hQ])
  rw [hP] at h₁
  exact hrs (Prod.mk.inj (List.mem_singleton.mp h₁)).1

/-- A union of two queries is nonredundant when neither is contained in the other. -/
theorem nonredundant_pair {A B : Query} (h₁ : ¬ Contained A B) (h₂ : ¬ Contained B A) :
    ∀ i j : Fin [A, B].length, i ≠ j → ¬ Contained ([A, B].get i) ([A, B].get j)
  | ⟨0, _⟩, ⟨0, _⟩ => fun hij => (hij rfl).elim
  | ⟨0, _⟩, ⟨1, _⟩ => fun _ => h₁
  | ⟨1, _⟩, ⟨0, _⟩ => fun _ => h₂
  | ⟨1, _⟩, ⟨1, _⟩ => fun hij => (hij rfl).elim
  | ⟨k + 2, hk⟩, _ => fun _ => by
    have h2 : [A, B].length = 2 := rfl
    omega
  | _, ⟨k + 2, hk⟩ => fun _ => by
    have h2 : [A, B].length = 2 := rfl
    omega

/-- `Q(x) :- R(x, y)` with `x, y = 0, 1`. -/
def rX : Query := ⟨[.var 0], [(0, [.var 0, .var 1])]⟩

/-- `Q(x) :- S(x, y)` with `x, y = 0, 1`. -/
def sX : Query := ⟨[.var 0], [(1, [.var 0, .var 1])]⟩

/-- `Q(z) :- S(z, w)` with `z, w = 5, 6`. -/
def sZ : Query := ⟨[.var 5], [(1, [.var 5, .var 6])]⟩

/-- `Q(x) :- R(x, 7)` with `x = 0` and the constant `7`. -/
def rC : Query := ⟨[.var 0], [(0, [.var 0, .const 7])]⟩

/-- `Q(z) :- R(z, 7)` with `z = 5` and the constant `7`. -/
def rCZ : Query := ⟨[.var 5], [(0, [.var 5, .const 7])]⟩

/-- `rC` is contained in `rCZ`; the two differ by a renaming of variables. -/
theorem rC_rCZ : Contained rC rCZ :=
  (contained_iff_hom _ _).mpr ⟨fun v => .var (v - 5), by unfold Hom; decide⟩

/-- `rCZ` is contained in `rC`. -/
theorem rCZ_rC : Contained rCZ rC :=
  (contained_iff_hom _ _).mpr ⟨fun v => .var (v + 5), by unfold Hom; decide⟩

/-- `sX` is contained in `sZ`; the two differ by a renaming of variables. -/
theorem sX_sZ : Contained sX sZ :=
  (contained_iff_hom _ _).mpr ⟨fun v => .var (v - 5), by unfold Hom; decide⟩

/-- `sZ` is contained in `sX`. -/
theorem sZ_sX : Contained sZ sX :=
  (contained_iff_hom _ _).mpr ⟨fun v => .var (v + 5), by unfold Hom; decide⟩

/-- `rC` is contained in `rX`: the homomorphism sends `y` to the constant `7`. -/
theorem rC_rX : Contained rC rX :=
  (contained_iff_hom _ _).mpr ⟨fun v => if v = 1 then .const 7 else .var v, by unfold Hom; decide⟩

/-- Two nonredundant unions, contained in each other: the theorem gives equal lengths and
matching disjuncts. -/
example : [rC, sX].length = [sZ, rCZ].length ∧
    (∀ q ∈ [rC, sX], ∃ q' ∈ [sZ, rCZ], Contained q q' ∧ Contained q' q) ∧
    ∀ q' ∈ [sZ, rCZ], ∃ q ∈ [rC, sX], Contained q' q ∧ Contained q q' := by
  refine length_eq_of_nonredundant_of_ucontained ?_ ?_
    (nonredundant_pair (not_contained_of_rel_ne rfl rfl (by decide))
      (not_contained_of_rel_ne rfl rfl (by decide)))
    (nonredundant_pair (not_contained_of_rel_ne rfl rfl (by decide))
      (not_contained_of_rel_ne rfl rfl (by decide)))
  · rw [ucontained_iff]
    intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨rCZ, by simp, rC_rCZ⟩
    · exact ⟨sZ, by simp, sX_sZ⟩
  · rw [ucontained_iff]
    intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨sX, by simp, sZ_sX⟩
    · exact ⟨rC, by simp, rCZ_rC⟩

/-- Nonredundancy is needed, and a union of comparable queries can be equivalent to one query:
`[rC, rX]` and `[rX]` are contained in each other but have different lengths. -/
example : UContained [rC, rX] [rX] ∧ UContained [rX] [rC, rX] ∧
    [rC, rX].length ≠ [rX].length := by
  refine ⟨?_, ?_, by simp⟩
  · rw [ucontained_iff]
    intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨rX, by simp, rC_rX⟩
    · exact ⟨rX, by simp, fun _ σ hσ => ⟨σ, hσ, rfl⟩⟩
  · rw [ucontained_iff]
    intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    subst hq
    exact ⟨rX, by simp, fun _ σ hσ => ⟨σ, hσ, rfl⟩⟩

/-- No query is equivalent to the union of the incomparable queries `rX` and `sX`. -/
example : ∀ q : Query, ¬ (UContained [q] [rX, sX] ∧ UContained [rX, sX] [q]) :=
  not_uequivalent_of_incomparable (not_contained_of_rel_ne rfl rfl (by decide))
    (not_contained_of_rel_ne rfl rfl (by decide))

end Cslib.Databases.ConjunctiveQueryUnionEquivalenceTests
