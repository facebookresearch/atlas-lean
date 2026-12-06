/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Hyperproperties

namespace Cslib.Temporal

-- A Boolean trace set is uniform at the first position iff it does not contain both first bits.
private def uniform : Set (ωLanguage Bool) :=
  {T | ¬ ((∃ t ∈ T, t 0 = false) ∧ (∃ t ∈ T, t 0 = true))}

private abbrev bits : Finset (List Bool) := {[false], [true]}

private theorem realizes_bits {T : ωLanguage Bool} (h : T ∉ uniform) :
    ∀ u ∈ bits, ∃ t ∈ T, ωSequence.take u.length t = u := by
  classical
  have hm : ¬ ¬ ((∃ t ∈ T, t 0 = false) ∧ (∃ t ∈ T, t 0 = true)) := h
  obtain ⟨⟨t, ht, ht₀⟩, ⟨s, hs, hs₀⟩⟩ := not_not.mp hm
  intro u hu
  simp only [bits, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨t, ht, by simp [ht₀]⟩
  · exact ⟨s, hs, by simp [hs₀]⟩

private theorem not_uniform_of_bits {T : ωLanguage Bool}
    (h : ∀ u ∈ bits, ∃ t ∈ T, ωSequence.take u.length t = u) : T ∉ uniform := by
  obtain ⟨t, ht, ht₀⟩ := h [false] (by decide)
  obtain ⟨s, hs, hs₀⟩ := h [true] (by decide)
  exact fun hT => hT ⟨⟨t, ht, by simpa using ht₀⟩, ⟨s, hs, by simpa using hs₀⟩⟩

private theorem top_not_uniform : (⊤ : ωLanguage Bool) ∉ uniform :=
  fun hT => hT ⟨⟨ωSequence.const false, ωLanguage.mem_top _, rfl⟩,
    ⟨ωSequence.const true, ωLanguage.mem_top _, rfl⟩⟩

private theorem singleton_uniform (t : ωSequence Bool) : ωLanguage.ofSet {t} ∈ uniform := by
  rintro ⟨⟨s, hs, hs₀⟩, ⟨r, hr, hr₀⟩⟩
  have hst : s = t := Set.mem_singleton_iff.mp hs
  have hrt : r = t := Set.mem_singleton_iff.mp hr
  subst s r
  rw [hs₀] at hr₀
  exact Bool.noConfusion hr₀

-- The two one-letter prefixes certify the failure independently of the safety predicates.
example : IsHypersafety uniform := isHypersafety_iff.mpr fun _ h =>
  ⟨bits, realizes_bits h, fun _ => not_uniform_of_bits⟩

private theorem uniform_k_safety {k : ℕ} (hk : 2 ≤ k) : IsKSafety k uniform := by
  have hcard : Finset.card bits = 2 := by decide
  exact isKSafety_iff.mpr fun _ h =>
    ⟨bits, hcard.symm ▸ hk, realizes_bits h, fun _ => not_uniform_of_bits⟩

example : IsKSafety 2 uniform := uniform_k_safety (by decide)
example : IsKSafety 3 uniform := uniform_k_safety (by decide)

-- At most one observed prefix always fits in a singleton trace set, including no observation.
example : ¬ IsKSafety 1 uniform := by
  intro h
  obtain ⟨M, hsize, _, hbad⟩ := isKSafety_iff.mp h ⊤ top_not_uniform
  obtain ⟨u, hu⟩ := Finset.card_le_one_iff_subset_singleton.mp hsize
  let t := u ++ω ωSequence.const false
  refine hbad (ωLanguage.ofSet {t}) (fun v hv => ?_) (singleton_uniform t)
  have heq : v = u := Finset.mem_singleton.mp (hu hv)
  subst v
  exact ⟨t, Set.mem_singleton t, by simpa [t] using
    (ωSequence.append_take (n := 0) u (ωSequence.const false)).symm⟩

-- A client can extract a two-prefix-bounded certificate for a concrete violating trace set.
example : ∃ M : Finset (List Bool), M.card ≤ 2 ∧
    ∀ T : ωLanguage Bool, (∀ u ∈ M, ∃ t ∈ T, ωSequence.take u.length t = u) → T ∉ uniform := by
  obtain ⟨M, hsize, _, hbad⟩ := isKSafety_iff.mp (uniform_k_safety (k := 2) le_rfl) ⊤ top_not_uniform
  exact ⟨M, hsize, hbad⟩

example : ¬ IsHyperliveness uniform := by
  intro h
  obtain ⟨T, hT, hobs⟩ := isHyperliveness_iff.mp h bits
  exact not_uniform_of_bits hobs hT

-- All finite Boolean observations, including the empty one, fit in the full trace set.
example : IsHyperliveness ({T | ∃ t : ωSequence Bool, t ∈ T} : Set (ωLanguage Bool)) := by
  refine isHyperliveness_iff.mpr fun _ => ⟨⊤, ⟨ωSequence.const false, ωLanguage.mem_top _⟩, ?_⟩
  intro u _
  refine ⟨u ++ω ωSequence.const false, ωLanguage.mem_top _, ?_⟩
  simpa using (ωSequence.append_take (n := 0) u (ωSequence.const false)).symm

-- The empty observation witnesses failure even at the empty trace set if no set satisfies H.
example : IsKSafety 0 (∅ : Set (ωLanguage Bool)) := by
  refine isKSafety_iff.mpr fun _ _ => ⟨∅, by simp, ?_, fun _ _ => Set.notMem_empty _⟩
  simp

-- A singleton observation of the empty prefix still needs an infinite trace to realize it.
example : ¬ IsHyperliveness (Set.univ : Set (ωLanguage Empty)) := by
  intro h
  obtain ⟨T, _, hobs⟩ := isHyperliveness_iff.mp h {[]}
  obtain ⟨t, _, _⟩ := hobs [] (Finset.mem_singleton_self _)
  exact (t 0).elim

end Cslib.Temporal
