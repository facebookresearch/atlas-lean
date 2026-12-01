/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SetFamily.ImprovedBoundsSunflowerLemma
public import MathlibExt.Combinatorics.SetFamily.SpreadDisjointMembers
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The improved sunflower bounds with an unspecified constant

The explicit bounds `SetFamily.exists_pairwiseDisjoint_of_isRelSpread` (spread families with
`κ ≥ 64 r (⌊log₂ ℓ⌋ + 1)`) and `SunflowerLemma.exists_isDeltaSystem_of_log_pow_lt_card`
(more than `(128 r (⌊log₂ w⌋ + 1)) ^ w` sets) give the forms in which the literature states them,
with an absolute constant and the natural logarithm:

* `SetFamily.exists_const_pairwiseDisjoint_of_isRelSpread`: a nonzero `κ`-spread family of
  nonempty sets of size at most `ℓ` with `κ ≥ C r log (ℓ r)` has `r` pairwise disjoint members;
* `SunflowerLemma.exists_const_isDeltaSystem_of_log_mul_pow_lt_card`: more than
  `(C r log (ℓ r)) ^ ℓ` sets of size `ℓ` contain a sunflower with `r` petals (the bound of Rao);
* `SunflowerLemma.exists_const_isDeltaSystem_of_log_pow_le_card`: for `r, ℓ ≥ 2`, at least
  `(C r log ℓ) ^ ℓ` sets of size `ℓ` contain a sunflower with `r` petals (the bound of Bell,
  Chueluecha and Warnke).

The proofs are those of the explicit bounds: a counting argument over colourings, not Rao's
coding argument and not a bound for a random set. Here the ground type is arbitrary: a finite
family lives on the finite union of its members.

## References

* A. Rao, *Coding for sunflowers*, Discrete Analysis 2020:2, arXiv:1909.04774v2, Theorem 1.
* T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*, Discrete Math. 344 (2021) 112367,
  arXiv:2009.09327v2, Theorem 1 and Lemma 2.
-/

open Finset

universe u

/-- For `ℓ, r ≥ 1` with `ℓ r ≥ 2`, `(⌊log₂ ℓ⌋ + 1) log 2 ≤ 2 log (ℓ r)`. -/
private lemma natLog_add_one_mul_log_two_le {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (h2 : 2 ≤ ℓ * r) : ((Nat.log 2 ℓ : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log ((ℓ : ℝ) * r) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2' : (2 : ℝ) ≤ ℓ * r := by exact_mod_cast h2
  have h1 : (Nat.log 2 ℓ : ℝ) * Real.log 2 ≤ Real.log ℓ := by
    have := Real.natLog_le_logb ℓ 2
    rw [Real.logb, Nat.cast_ofNat, le_div_iff₀ hl2] at this
    exact_mod_cast this
  have h3 : Real.log ℓ ≤ Real.log ((ℓ : ℝ) * r) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h4 : Real.log 2 ≤ Real.log ((ℓ : ℝ) * r) := Real.log_le_log two_pos h2'
  nlinarith

namespace SetFamily

/-- **Spread families contain many pairwise disjoint members, with an absolute constant.** There
is a real constant `C` such that for every finite type `α`, all natural numbers `r` and `ℓ` and
every real `κ > 1` with `κ ≥ C r log (ℓ r)`, every nonzero multiset `F` of nonempty finite subsets
of `α`, each with at most `ℓ` elements, that is relatively `κ`-spread has `r` pairwise disjoint
members. Here `log` is the natural logarithm, and `C = 128 / log 2` works.

The form is that of Bell, Chueluecha and Warnke, *Note on sunflowers*, Discrete Math. 344
(2021), Lemma 2, for relative spreadness and sets of size at most `ℓ`; the proof is that of
`exists_pairwiseDisjoint_of_isRelSpread`. -/
public theorem exists_const_pairwiseDisjoint_of_isRelSpread :
    ∃ C : ℝ, ∀ {α : Type u} [Finite α] (F : Multiset (Finset α)) (κ : Set.Ioi (1 : ℝ))
      (r ℓ : ℕ), F ≠ 0 → (∀ A ∈ F, A.Nonempty) → (∀ A ∈ F, #A ≤ ℓ) → IsRelSpread F κ →
        C * r * Real.log (ℓ * r) ≤ κ → ∃ G : Finset (Finset α), #G = r ∧ (∀ A ∈ G, A ∈ F) ∧
          (G : Set (Finset α)).PairwiseDisjoint id := by
  refine ⟨128 / Real.log 2, fun {α} _ F κ r ℓ hF hne hℓ hs hκ => ?_⟩
  have hκ1 : (1 : ℝ) < κ := κ.2
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact exists_pairwiseDisjoint_of_isRelSpread hF hne hℓ hs (by simp; linarith)
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hF
  have hℓ1 : 1 ≤ ℓ := (card_pos.2 (hne a ha)).trans_le (hℓ a ha)
  by_cases h11 : ℓ * r < 2
  · have hr1 : r = 1 := by nlinarith
    subst hr1
    classical
    refine ⟨{a}, card_singleton a, by simpa using ha, ?_⟩
    simp
  push Not at h11
  refine exists_pairwiseDisjoint_of_isRelSpread hF hne hℓ hs (hκ.trans' ?_)
  have hkey := natLog_add_one_mul_log_two_le hℓ1 hr h11
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr' : (0 : ℝ) ≤ r := by positivity
  rw [show 128 / Real.log 2 * r * Real.log (ℓ * r) = 128 * r * Real.log (ℓ * r) / Real.log 2 by
    ring, le_div_iff₀ hl2]
  nlinarith

end SetFamily

namespace MathlibExt.Combinatorics.SetFamily.SunflowerLemma

/-- `exists_isDeltaSystem_of_log_pow_lt_card` for a family of finite sets of an arbitrary type:
the family lives on the finite union of its members. -/
private lemma exists_isDeltaSystem_of_log_pow_lt_card' {α : Type*} [DecidableEq α] (r w : ℕ)
    (F : Finset (Finset α)) (hF : ∀ A ∈ F, #A ≤ w)
    (hcard : (128 * r * (Nat.log 2 w + 1)) ^ w < #F) :
    ∃ S ⊆ F, #S = r ∧ IsDeltaSystem S := by
  set U := F.biUnion id
  let e : Finset U ↪ Finset α := ⟨fun B => B.map (Function.Embedding.subtype _),
    Finset.map_injective _⟩
  set F' : Finset (Finset U) := univ.filter fun B => e B ∈ F
  have hmap : F'.map e = F := by
    ext A
    simp only [mem_map, F', mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact hB
    · intro hA
      have h : e (A.subtype (· ∈ U)) = A := by
        simp only [e, Function.Embedding.coeFn_mk]
        rw [subtype_map_of_mem (s := A) (p := fun x => x ∈ U) fun x hx =>
          mem_biUnion.2 ⟨A, hA, hx⟩]
      exact ⟨_, by rw [h]; exact hA, h⟩
  have hF' : ∀ B ∈ F', #B ≤ w := fun B hB => by
    have := hF (e B) (mem_filter.1 hB).2
    simpa [e] using this
  have hcard' : (128 * r * (Nat.log 2 w + 1)) ^ w < #F' := by
    rwa [← card_map e, hmap]
  obtain ⟨S', hS'F, hS', Y, hY⟩ := exists_isDeltaSystem_of_log_pow_lt_card r w F' hF' hcard'
  refine ⟨S'.map e, ?_, by rw [card_map, hS'], Y.map (Function.Embedding.subtype _), ?_⟩
  · rw [← hmap]
    exact map_subset_map.2 hS'F
  · intro A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := mem_map.1 hA
    obtain ⟨B', hB', rfl⟩ := mem_map.1 hB
    have hne : A' ≠ B' := fun h => hAB (h ▸ rfl)
    simp only [e, Function.Embedding.coeFn_mk]
    rw [← map_inter, hY A' hA' B' hB' hne]

/-- **Rao's sunflower bound.** There is a real constant `C` such that for every type `α` and all
natural numbers `r` and `ℓ`, every finite family of more than `(C r log (ℓ r)) ^ ℓ` finite subsets
of `α`, each with exactly `ℓ` elements, contains a sunflower with `r` petals. Here `log` is the
natural logarithm, and `C = 256 / log 2` works.

This is the statement of A. Rao, *Coding for sunflowers*, Discrete Analysis 2020:2, Theorem 1;
the proof here is `exists_isDeltaSystem_of_log_pow_lt_card`, by counting colourings, not Rao's
coding argument. -/
public theorem exists_const_isDeltaSystem_of_log_mul_pow_lt_card :
    ∃ C : ℝ, ∀ {α : Type u} [DecidableEq α] (r ℓ : ℕ) (F : Finset (Finset α)),
      (∀ A ∈ F, #A = ℓ) → (C * r * Real.log (ℓ * r)) ^ ℓ < #F →
        ∃ S ⊆ F, #S = r ∧ IsDeltaSystem S := by
  refine ⟨256 / Real.log 2, fun {α} _ r ℓ F hF hcard => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, empty_subset _, rfl, ∅, by simp⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exfalso
    have : F ⊆ {∅} := fun A hA => mem_singleton.2 (card_eq_zero.1 (hF A hA))
    have := card_le_card this
    rw [card_singleton] at this
    simp at hcard
    omega
  by_cases h11 : ℓ * r < 2
  · have hr1 : r = 1 := by nlinarith
    have hℓ1 : ℓ = 1 := by nlinarith
    subst hr1 hℓ1
    obtain ⟨a, ha⟩ := card_pos.1 (by exact_mod_cast (by simpa using hcard : (0 : ℝ) < #F))
    exact ⟨{a}, singleton_subset_iff.2 ha, card_singleton a, ∅, by simp⟩
  push Not at h11
  refine exists_isDeltaSystem_of_log_pow_lt_card' r ℓ F (fun A hA => (hF A hA).le) ?_
  have hkey := natLog_add_one_mul_log_two_le hℓ hr h11
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr' : (0 : ℝ) ≤ r := by positivity
  have hbase : ((128 * r * (Nat.log 2 ℓ + 1) : ℕ) : ℝ) ≤
      256 / Real.log 2 * r * Real.log (ℓ * r) := by
    rw [show 256 / Real.log 2 * r * Real.log (ℓ * r) = 256 * r * Real.log (ℓ * r) / Real.log 2
      by ring, le_div_iff₀ hl2]
    push_cast
    nlinarith
  have := (pow_le_pow_left₀ (by positivity) hbase ℓ).trans_lt hcard
  exact_mod_cast this

/-- **The sunflower bound of Bell, Chueluecha and Warnke.** There is a real constant `C` such that
for all natural numbers `r, ℓ ≥ 2` and every type `α`, every finite family of at least
`(C r log ℓ) ^ ℓ` finite subsets of `α`, each with exactly `ℓ` elements, contains a sunflower with
`r` petals. Here `log` is the natural logarithm, and `C = 512 / log 2` works.

This is the statement of T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*, Discrete
Math. 344 (2021), Theorem 1; the proof here is `exists_isDeltaSystem_of_log_pow_lt_card`. -/
public theorem exists_const_isDeltaSystem_of_log_pow_le_card :
    ∃ C : ℝ, ∀ {α : Type u} [DecidableEq α] (r ℓ : ℕ), 2 ≤ r → 2 ≤ ℓ →
      ∀ F : Finset (Finset α), (∀ A ∈ F, #A = ℓ) → (C * r * Real.log ℓ) ^ ℓ ≤ #F →
        ∃ S ⊆ F, #S = r ∧ IsDeltaSystem S := by
  refine ⟨512 / Real.log 2, fun {α} _ r ℓ hr hℓ F hF hcard => ?_⟩
  refine exists_isDeltaSystem_of_log_pow_lt_card' r ℓ F (fun A hA => (hF A hA).le) ?_
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (Nat.log 2 ℓ : ℝ) * Real.log 2 ≤ Real.log ℓ := by
    have := Real.natLog_le_logb ℓ 2
    rw [Real.logb, Nat.cast_ofNat, le_div_iff₀ hl2] at this
    exact_mod_cast this
  have h4 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos hℓ'
  have hbase : ((128 * r * (Nat.log 2 ℓ + 1) : ℕ) : ℝ) < 512 / Real.log 2 * r * Real.log ℓ := by
    rw [show 512 / Real.log 2 * r * Real.log ℓ = 512 * r * Real.log ℓ / Real.log 2 by ring,
      lt_div_iff₀ hl2]
    push_cast
    nlinarith
  have := (pow_lt_pow_left₀ hbase (by positivity) (by omega : ℓ ≠ 0)).trans_le hcard
  exact_mod_cast this

end MathlibExt.Combinatorics.SetFamily.SunflowerLemma
