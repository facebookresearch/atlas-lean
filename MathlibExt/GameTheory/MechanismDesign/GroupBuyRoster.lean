/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Minimum viable group orders and coalition-proof membership -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GroupBuyRoster
open Finset

/-- **A viable group order.** The empty order is always possible and costs nobody
anything. A nonempty order needs at least $q$ subscribers; at size $m$ each pays $f(m)$.
All subscribers must bid at least this fee, with equality sufficient. A nonmember pays
nothing and receives no service. The value of $f(0)$ does not affect viability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.2.2, p. 269, compares truthful
and alternative reports. The minimum-size group purchase is defined here. -/
def Viable {I : Type*} (q : ℕ) (f : ℕ → ℝ) (b : I → ℝ) (S : Finset I) :=
  S=∅ ∨ q ≤ S.card ∧ ∀ i ∈ S, f S.card ≤ b i

/-- **Largest feasible order and immunity to a weakly profitable group deviation.** In a
finite buyer population, fees are weakly decreasing at positive roster sizes. For every
report there is a largest viable set under inclusion; equivalently it is the only
viable roster of maximum cardinality. Give each subscriber its true value minus the
roster fee. Starting at true reports, suppose only coalition members change their bids
and every member weakly gains. The new roster must be a subset of the old one, nobody
in the population can strictly gain, and all coalition members receive exactly their old
utility. Coalitions may include outsiders as well as prior subscribers and may submit
negative bids. The claim includes an unmet minimum size and participation ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.2.2, p. 269, defines individual
truthfulness. The largest-roster rule and coordinated report comparison are proved here. -/
theorem groupTruth {I : Type*} [Finite I] (q : ℕ) (f : ℕ → ℝ)
    (fall : ∀ m n, 0 < m → m ≤ n → f n ≤ f m) :
    ∃ W : (I → ℝ) → Finset I, (∀ b, IsGreatest {S | Viable q f b S} (W b) ∧
      ∀ S, Viable q f b S → (S.card=(W b).card ↔ S=W b)) ∧
      let u := fun (v : I → ℝ) (S : Finset I) i =>
        @ite _ (i ∈ S) (Classical.propDecidable _) (v i - f S.card) 0
      ∀ (v b : I → ℝ) (C : Finset I), (∀ i ∉ C, b i=v i) →
        (∀ i ∈ C, u v (W v) i ≤ u v (W b) i) → W b ⊆ W v ∧
          (∀ i, u v (W b) i ≤ u v (W v) i) ∧ (∀ i ∈ C, u v (W b) i=u v (W v) i) := by
  classical
  let _ := Fintype.ofFinite I
  have existsW (b : I → ℝ) : ∃ S : Finset I, IsGreatest {T | Viable q f b T} S := by
    let all := univ.filter (Viable q f b)
    have empty : (∅ : Finset I) ∈ all := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
    obtain ⟨S, mem, maximal⟩ := exists_max_image all card ⟨_, empty⟩
    have safe := (mem_filter.mp mem).2
    refine ⟨S, safe, ?_⟩; intro T good
    have closed : Viable q f b (T ∪ S) := by
      rcases good with rfl|⟨sz, ok⟩
      · simpa using safe
      rcases safe with rfl|⟨_, safe⟩
      · rw [union_empty]; exact Or.inr ⟨sz, ok⟩
      refine Or.inr ⟨sz.trans (card_le_card subset_union_left), ?_⟩; intro i hi
      rcases mem_union.mp hi with s|s
      · exact (fall _ _ (card_pos.mpr ⟨i, s⟩) (card_le_card subset_union_left)).trans (ok _ s)
      · exact (fall _ _ (card_pos.mpr ⟨i, s⟩) (card_le_card subset_union_right)).trans (safe _ s)
    have size := maximal (T ∪ S) (mem_filter.mpr ⟨mem_univ _, closed⟩)
    have eq : S=T ∪ S := eq_of_subset_of_card_le subset_union_right size
    exact eq ▸ subset_union_left
  choose W cert using existsW; refine ⟨W, fun b => ⟨cert b, ?_⟩, ?_⟩
  · intro S feasible; constructor
    · intro eq; exact eq_of_subset_of_card_le ((cert b).2 feasible) eq.ge
    · rintro rfl; rfl
  · intro u v b C outside win
    have ir i : 0 ≤ u v (W v) i := by
      dsimp [u]; split_ifs with inside
      · rcases (cert v).1 with empty|⟨_, ok⟩
        · simp [empty] at inside
        · exact sub_nonneg.mpr (ok i inside)
      · rfl
    have viable : Viable q f v (W b) := by
      rcases (cert b).1 with empty|⟨sz, ok⟩
      · exact Or.inl empty
      · refine Or.inr ⟨sz, ?_⟩; intro i inside; by_cases c : i ∈ C
        · have h := (ir i).trans (win i c); simpa [u, inside] using h
        · rw [← outside i c]; exact ok _ inside
    have sub := (cert v).2 viable; have lose i : u v (W b) i ≤ u v (W v) i := by
      by_cases mem : i ∈ W b
      · simp only [u, ite_eq_left mem, ite_eq_left (sub mem)]
        exact sub_le_sub_left (fall _ _ (card_pos.mpr ⟨i, mem⟩) (card_le_card sub)) _
      · simpa only [u, ite_eq_right mem] using ir i
    exact ⟨sub, lose, fun i hi => le_antisymm (lose i) (win i hi)⟩

end MathlibExt.GameTheory.GroupBuyRoster
