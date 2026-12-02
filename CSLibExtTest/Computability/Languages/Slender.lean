/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.Slender

namespace Cslib.Language

open scoped Computability ENat

private def sample : Language Bool := {[], [false], [true], [false, true]}

-- Count distinct words of exactly the requested length, including length zero.
example : countAtLength sample 0 = 1 := by
  have h : lengthFiber sample 0 = {[]} := by
    ext w
    change (w = [] ∨ w = [false] ∨ w = [true] ∨ w = [false, true]) ∧ w.length = 0 ↔ w = []
    constructor
    · exact fun hw => List.length_eq_zero_iff.mp hw.2
    · rintro rfl
      exact ⟨.inl rfl, rfl⟩
  simp [countAtLength, h]

example : countAtLength sample 1 = 2 := by
  classical
  let S : Finset (List Bool) := {[false], [true]}
  have h : lengthFiber sample 1 = (S : Set (List Bool)) := by
    ext w
    have H : w ∈ lengthFiber sample 1 ↔ w = [false] ∨ w = [true] := by
      change (w = [] ∨ w = [false] ∨ w = [true] ∨ w = [false, true]) ∧ w.length = 1 ↔ _
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hn⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp
    simpa [S] using H
  rw [countAtLength, h, Set.encard_coe_eq_coe_finsetCard]
  rfl

-- The convention excludes zero even for the empty language.
example : ¬ IsKSlender (0 : Language Bool) 0 := fun h => Nat.lt_irrefl 0 h.1

-- Thinness is a per-length condition, not a bound on the total size of the language.
example : IsThin ({[], [true]} : Language Bool) := by
  apply isThin_iff.mpr
  intro u v hu hv hlen
  change u = [] ∨ u = [true] at hu
  change v = [] ∨ v = [true] at hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

-- The two length-one words contribute to the sum of the bounds.
example : IsKSlender (({[false]} : Language Bool) + {[true]}) 2 := by
  have h (a : Bool) : IsThin ({[a]} : Language Bool) := by
    apply isThin_iff.mpr
    intro u v hu hv _
    exact (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm
  exact IsKSlender.union (h false) (h true)

example : ¬ IsThin sample := by
  intro h
  have hu : [false] ∈ sample := Or.inr (Or.inl rfl)
  have hv : [true] ∈ sample := Or.inr (Or.inr (Or.inl rfl))
  have he := isThin_iff.mp h [false] [true] hu hv rfl
  simp at he

-- With infinitely many possible letters there can be infinitely many words of one length.
private def singletons : Language ℕ := Set.range (fun a : ℕ => [a])

example : countAtLength singletons 1 = ⊤ := by
  have h : lengthFiber singletons 1 = singletons := by
    ext w
    constructor
    · exact fun h => h.1
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a, rfl⟩, rfl⟩
  rw [countAtLength, h]
  change (Set.range (fun a : ℕ => [a])).encard = ⊤
  exact Set.encard_eq_top_iff.mpr
    (Set.infinite_range_of_injective fun _ _ e => (List.cons.inj e).1)

private theorem blockLetter {a b : Bool} {w : List Bool}
    (hw : w ∈ ({[a]} : Language Bool)∗) (hb : b ∈ w) : b = a := by
  obtain ⟨ws, rfl, hs⟩ := Language.mem_kstar.mp hw
  obtain ⟨v, hv, hb⟩ := List.mem_flatten.mp hb
  have he : v = [a] := Set.mem_singleton_iff.mp (hs v hv)
  exact List.mem_singleton.mp (he ▸ hb)

-- The order of prescribed blocks matters and a block can have length zero.
example : [false, true, true] ∈ letterBlockLanguage [false, true] := by
  change [false] ++ [true, true] ∈ ({[false]} : Language Bool)∗ * (({[true]} : Language Bool)∗ * 1)
  rw [mul_one]
  refine Language.append_mem_mul (Language.mem_kstar.mpr ⟨[[false]], rfl, ?_⟩)
    (Language.mem_kstar.mpr ⟨[[true], [true]], rfl, ?_⟩)
  · intro w hw
    exact Set.mem_singleton_iff.mpr (List.mem_singleton.mp hw)
  · intro w hw
    exact Set.mem_singleton_iff.mpr (by simpa using hw)

example : [true] ∈ letterBlockLanguage [false, true] := by
  change [] ++ [true] ∈ ({[false]} : Language Bool)∗ * (({[true]} : Language Bool)∗ * 1)
  rw [mul_one]
  exact Language.append_mem_mul (Language.nil_mem_kstar _)
    (Language.mem_kstar.mpr ⟨[[true]], rfl,
      fun _ hw => Set.mem_singleton_iff.mpr (List.mem_singleton.mp hw)⟩)

example : [true, false] ∉ letterBlockLanguage [false, true] := by
  change [true, false] ∉ ({[false]} : Language Bool)∗ * (({[true]} : Language Bool)∗ * 1)
  rw [mul_one, Language.mem_mul]
  rintro ⟨u, hu, v, hv, h⟩
  cases u with
  | nil =>
    have hmem : false ∈ v := by rw [List.nil_append] at h; simp [h]
    exact Bool.noConfusion (blockLetter hv hmem)
  | cons b u =>
    have he : b = true := (List.cons.inj h).1
    subst b
    exact Bool.noConfusion (blockLetter hu List.mem_cons_self)

example : ([] : List Bool) ∈ letterBlockLanguage [] := Language.nil_mem_one

example : IsLetterBounded (letterBlockLanguage [false, true]) ∧
    ¬ IsSlender (letterBlockLanguage [false, true]) :=
  ⟨⟨[false, true], le_rfl⟩, not_isSlender_two_blocks (by decide)⟩

end Cslib.Language
