/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import MathlibExt.Combinatorics.SimpleGraph.ThresholdFunctions
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Positivity

/-!
# Long cycles in random subgraphs with large minimum degree

Theorem 1.3 of Krivelevich, Lee and Sudakov, arXiv:1207.0312v3, page 3;
also Theorem 1 of Riordan, arXiv:1308.3144v1, page 1.

The proof is promoted from this repository's FormalizedPapers formalization in
`FormalizedPapers.Combinatorics.KrivelevichLeeSudakov2013.LongCycles.Basic`.
It uses finite independent-edge sums, normal spanning forests, and sprinkling.
-/

namespace SimpleGraph

open Filter Finset MeasureTheory Subtype unitInterval
open scoped Topology

private noncomputable def graphMinimumDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact G.minDegree

section IndependentEdges

private noncomputable def weight {α : Type*} (E s : Finset α) (p : ℝ) : ℝ :=
  p ^ s.card * (1 - p) ^ (E.card - s.card)

private noncomputable def probability {α : Type*} (E : Finset α) (p : ℝ)
    (P : Finset α → Prop) : ℝ := by
  classical
  exact ∑ s ∈ E.powerset, if P s then weight E s p else 0

private lemma weight_nonneg {α : Type*} (E s : Finset α) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ weight E s p := by
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

private lemma probability_nonneg {α : Type*} (E : Finset α) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P : Finset α → Prop) :
    0 ≤ probability E p P := by
  classical
  exact sum_nonneg fun s _ ↦ by
    split_ifs
    · exact weight_nonneg E s hp hp'
    · exact le_rfl

private lemma probability_mono {α : Type*} (E : Finset α) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {P Q : Finset α → Prop}
    (h : ∀ s ⊆ E, P s → Q s) : probability E p P ≤ probability E p Q := by
  classical
  unfold probability
  apply sum_le_sum
  intro s hs
  have hsE : s ⊆ E := mem_powerset.mp hs
  split_ifs with hP hQ hQ
  · exact le_rfl
  · exact (hQ (h s hsE hP)).elim
  · exact weight_nonneg E s hp hp'
  · exact le_rfl

private lemma weight_insert_out {α : Type*} [DecidableEq α] {E s : Finset α} {a : α}
    (ha : a ∉ E) (hs : s ⊆ E) (p : ℝ) :
    weight (insert a E) s p = (1 - p) * weight E s p := by
  have hc := card_le_card hs
  unfold weight
  rw [card_insert_of_notMem ha, show E.card + 1 - s.card = E.card - s.card + 1 by omega,
    pow_succ]
  ring

private lemma weight_insert_in {α : Type*} [DecidableEq α] {E s : Finset α} {a : α}
    (ha : a ∉ E) (hs : s ⊆ E) (p : ℝ) :
    weight (insert a E) (insert a s) p = p * weight E s p := by
  have has : a ∉ s := fun h ↦ ha (hs h)
  unfold weight
  rw [card_insert_of_notMem ha, card_insert_of_notMem has, Nat.add_sub_add_right, pow_succ]
  ring

private lemma sum_weight {α : Type*} (E : Finset α) (p : ℝ) :
    ∑ s ∈ E.powerset, weight E s p = 1 := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [weight]
  | @insert a E ha ih =>
    rw [sum_powerset_insert ha]
    have h₀ : (∑ s ∈ E.powerset, weight (insert a E) s p) =
        (1 - p) * ∑ s ∈ E.powerset, weight E s p := by
      rw [mul_sum]
      exact sum_congr rfl fun s hs ↦ weight_insert_out ha (mem_powerset.mp hs) p
    have h₁ : (∑ s ∈ E.powerset, weight (insert a E) (insert a s) p) =
        p * ∑ s ∈ E.powerset, weight E s p := by
      rw [mul_sum]
      exact sum_congr rfl fun s hs ↦ weight_insert_in ha (mem_powerset.mp hs) p
    rw [h₀, h₁, ih]
    ring

private lemma probability_true {α : Type*} (E : Finset α) (p : ℝ) :
    probability E p (fun _ ↦ True) = 1 := by
  classical
  simpa [probability] using sum_weight E p

private lemma probability_le_one {α : Type*} (E : Finset α) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P : Finset α → Prop) :
    probability E p P ≤ 1 := by
  rw [← probability_true E p]
  exact probability_mono E hp hp' fun _ _ _ ↦ True.intro

private lemma probability_compl {α : Type*} (E : Finset α) (p : ℝ) (P : Finset α → Prop) :
    probability E p (fun s ↦ ¬ P s) = 1 - probability E p P := by
  classical
  have he : probability E p (fun s ↦ ¬ P s) + probability E p P = 1 := by
    unfold probability
    rw [← sum_add_distrib]
    rw [← sum_weight E p]
    apply sum_congr rfl
    intro s hs
    split_ifs <;> simp_all
  linarith

private lemma probability_or_le {α : Type*} (E : Finset α) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P Q : Finset α → Prop) :
    probability E p (fun s ↦ P s ∨ Q s) ≤ probability E p P + probability E p Q := by
  classical
  unfold probability
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have hw := weight_nonneg E s hp hp'
  by_cases hP : P s <;> by_cases hQ : Q s <;> simp [hP, hQ]
  linarith

private lemma probability_exists_le {α β : Type*} (E : Finset α) (B : Finset β) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P : β → Finset α → Prop) :
    probability E p (fun s ↦ ∃ b ∈ B, P b s) ≤ ∑ b ∈ B, probability E p (P b) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [probability]
  | @insert b B hb ih =>
    simp only [mem_insert, exists_eq_or_imp, sum_insert hb]
    exact (probability_or_le E hp hp' (P b) (fun s ↦ ∃ b ∈ B, P b s)).trans
      (add_le_add_right ih _)

private lemma probability_insert {α : Type*} [DecidableEq α] {E : Finset α} {a : α}
    (ha : a ∉ E) (p : ℝ) (P : Finset α → Prop) :
    probability (insert a E) p P =
      (1 - p) * probability E p P + p * probability E p (fun s ↦ P (insert a s)) := by
  classical
  unfold probability
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro s hs
    by_cases h : P s
    · simp only [h, ↓reduceIte]
      exact weight_insert_out ha (mem_powerset.mp hs) p
    · simp [h]
  · apply sum_congr rfl
    intro s hs
    by_cases h : P (insert a s)
    · simp only [h, ↓reduceIte]
      exact weight_insert_in ha (mem_powerset.mp hs) p
    · simp [h]

private lemma probability_avoid {α : Type*} {E A : Finset α}
    (hAE : A ⊆ E) (p : ℝ) :
    probability E p (fun s ↦ Disjoint s A) = (1 - p) ^ A.card := by
  classical
  induction E using Finset.induction_on generalizing A with
  | empty =>
    have : A = ∅ := subset_empty.mp hAE
    subst A
    simp [probability, weight]
  | @insert a E ha ih =>
    by_cases haA : a ∈ A
    · have hsub : A.erase a ⊆ E := by
        intro x hx
        have hh := hAE (mem_of_mem_erase hx)
        rcases mem_insert.mp hh with hh | hh
        · exact ((mem_erase.mp hx).1 hh).elim
        · exact hh
      have hno : probability E p (fun s ↦ Disjoint (insert a s) A) = 0 := by
        unfold probability
        apply sum_eq_zero
        intro s hs
        simp [Finset.disjoint_left, haA]
      have hsame : probability E p (fun s ↦ Disjoint s A) =
          probability E p (fun s ↦ Disjoint s (A.erase a)) := by
        unfold probability
        apply sum_congr rfl
        intro s hs
        have has : a ∉ s := fun h ↦ ha ((mem_powerset.mp hs) h)
        have he : Disjoint s A ↔ Disjoint s (A.erase a) := by
          simp only [Finset.disjoint_left, mem_erase]
          constructor
          · intro h x hx hh
            exact h hx hh.2
          · intro h x hx hh
            exact h hx ⟨fun he ↦ has (he ▸ hx), hh⟩
        by_cases hh : Disjoint s A
        · simp only [hh, he.mp hh, ↓reduceIte]
        · have hh' : ¬ Disjoint s (A.erase a) := fun h ↦ hh (he.mpr h)
          simp only [hh, hh', ↓reduceIte]
      rw [probability_insert ha, hno, hsame, ih hsub, mul_zero, add_zero]
      have hcard : A.card = (A.erase a).card + 1 := by rw [card_erase_of_mem haA]; have := card_pos.mpr ⟨a, haA⟩; omega
      rw [hcard, pow_succ]
      ring
    · have hsub : A ⊆ E := by
        intro x hx
        rcases mem_insert.mp (hAE hx) with he | he
        · subst x
          exact (haA hx).elim
        · exact he
      have heq : (fun s : Finset α ↦ Disjoint (insert a s) A) =
          (fun s : Finset α ↦ Disjoint s A) := by
        funext s
        simp [haA]
      rw [probability_insert ha, heq, ih hsub]
      ring

private noncomputable def expectation {α : Type*} (E : Finset α) (p : ℝ)
    (f : Finset α → ℝ) : ℝ :=
  ∑ s ∈ E.powerset, weight E s p * f s

private lemma expectation_mono {α : Type*} (E : Finset α) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ s ⊆ E, f s ≤ g s) : expectation E p f ≤ expectation E p g := by
  classical
  exact sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (h s (mem_powerset.mp hs))
    (weight_nonneg E s hp hp')

private lemma expectation_insert {α : Type*} [DecidableEq α] {E : Finset α} {a : α}
    (ha : a ∉ E) (p : ℝ) (f : Finset α → ℝ) :
    expectation (insert a E) p f = (1 - p) * expectation E p f +
      p * expectation E p (fun s ↦ f (insert a s)) := by
  unfold expectation
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro s hs
    rw [weight_insert_out ha (mem_powerset.mp hs)]
    ring
  · apply sum_congr rfl
    intro s hs
    rw [weight_insert_in ha (mem_powerset.mp hs)]
    ring

private lemma expectation_sum {α β : Type*} (E : Finset α) (B : Finset β) (p : ℝ)
    (f : β → Finset α → ℝ) :
    expectation E p (fun s ↦ ∑ b ∈ B, f b s) = ∑ b ∈ B, expectation E p (f b) := by
  unfold expectation
  simp_rw [mul_sum]
  exact sum_comm

private lemma expectation_mul_const {α : Type*} (E : Finset α) (p c : ℝ)
    (f : Finset α → ℝ) :
    expectation E p (fun s ↦ c * f s) = c * expectation E p f := by
  unfold expectation
  rw [mul_sum]
  apply sum_congr rfl
  intro s hs
  ring

private lemma expectation_add {α : Type*} (E : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    expectation E p (fun s ↦ f s + g s) = expectation E p f + expectation E p g := by
  unfold expectation
  simp only [mul_add, sum_add_distrib]

open scoped Classical in
private lemma expectation_indicator {α : Type*} (E : Finset α) (p : ℝ) (P : Finset α → Prop)
    [DecidablePred P] :
    expectation E p (fun s ↦ if P s then 1 else 0) = probability E p P := by
  classical
  unfold expectation probability
  apply sum_congr rfl
  intro s hs
  by_cases h : P s <;> simp [h]

private lemma probability_markov {α : Type*} (E : Finset α) {p a : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 < a) (f : Finset α → ℝ)
    (hf : ∀ s ⊆ E, 0 ≤ f s) :
    probability E p (fun s ↦ a ≤ f s) ≤ expectation E p f / a := by
  classical
  rw [le_div_iff₀ ha, mul_comm, ← expectation_indicator, ← expectation_mul_const]
  apply expectation_mono E hp hp'
  intro s hs
  split_ifs with h
  · simpa using h
  · simpa using hf s hs

private lemma union_expectation {α : Type*} [DecidableEq α] (E : Finset α) (p q : ℝ)
    (f : Finset α → ℝ) :
    expectation E p (fun s ↦ expectation E q (fun t ↦ f (s ∪ t))) =
      expectation E (p + q - p * q) f := by
  classical
  induction E using Finset.induction_on generalizing f with
  | empty => simp [expectation, weight]
  | @insert a E ha ih =>
    rw [expectation_insert ha, expectation_insert ha]
    have h₀ : expectation E p (fun s ↦ expectation (insert a E) q (fun t ↦ f (s ∪ t))) =
        (1 - q) * expectation E (p + q - p * q) f +
          q * expectation E (p + q - p * q) (fun s ↦ f (insert a s)) := by
      simp_rw [expectation_insert ha, expectation_add, expectation_mul_const]
      rw [ih]
      have he : (fun s ↦ expectation E q (fun t ↦ f (s ∪ insert a t))) =
          (fun s ↦ expectation E q (fun t ↦ f (insert a (s ∪ t)))) := by
        funext s
        simp [union_insert]
      rw [he, ih (fun s ↦ f (insert a s))]
    have h₁ : expectation E p (fun s ↦ expectation (insert a E) q (fun t ↦ f (insert a s ∪ t))) =
        expectation E (p + q - p * q) (fun s ↦ f (insert a s)) := by
      simp_rw [expectation_insert ha, expectation_add, expectation_mul_const]
      simp only [insert_union, insert_union, union_insert, insert_idem]
      rw [ih (fun s ↦ f (insert a s))]
      ring
    rw [h₀, h₁]
    ring

private lemma probability_congr {α : Type*} (E : Finset α) (p : ℝ)
    {P Q : Finset α → Prop} (h : ∀ s ⊆ E, P s ↔ Q s) :
    probability E p P = probability E p Q := by
  classical
  unfold probability
  apply sum_congr rfl
  intro s hs
  by_cases hP : P s
  · simp [hP, (h s (mem_powerset.mp hs)).mp hP]
  · have hQ : ¬ Q s := fun hh ↦ hP ((h s (mem_powerset.mp hs)).mpr hh)
    simp [hP, hQ]

open scoped Classical in
private lemma probability_cylinder {α : Type*} (E A B : Finset α) (p : ℝ)
    (hA : A ⊆ E) (hB : B ⊆ E) (hAB : Disjoint A B) :
    probability E p (fun s ↦ A ⊆ s ∧ Disjoint s B) = p ^ A.card * (1 - p) ^ B.card := by
  classical
  induction E using Finset.induction_on generalizing A B with
  | empty =>
    have ha : A = ∅ := subset_empty.mp hA
    have hb : B = ∅ := subset_empty.mp hB
    subst A
    subst B
    simp [probability, weight]
  | @insert a E ha ih =>
    have sub_erase : ∀ C : Finset α, C ⊆ insert a E → C.erase a ⊆ E := by
      intro C hC x hx
      rcases mem_insert.mp (hC (mem_of_mem_erase hx)) with he | he
      · exact ((mem_erase.mp hx).1 he).elim
      · exact he
    have sub_of_not : ∀ C : Finset α, C ⊆ insert a E → a ∉ C → C ⊆ E := by
      intro C hC hn x hx
      rcases mem_insert.mp (hC hx) with he | he
      · exact (hn (he ▸ hx)).elim
      · exact he
    by_cases haA : a ∈ A
    · have haB : a ∉ B := fun h ↦ Finset.disjoint_left.mp hAB haA h
      have hBE := sub_of_not B hB haB
      have hAB' := hAB.mono_left (erase_subset a A)
      have h₀ : probability E p (fun s ↦ A ⊆ s ∧ Disjoint s B) = 0 := by
        unfold probability
        apply sum_eq_zero
        intro s hs
        have hn : ¬ A ⊆ s := fun hh ↦ ha ((mem_powerset.mp hs) (hh haA))
        simp [hn]
      have h₁ : probability E p (fun s ↦ A ⊆ insert a s ∧ Disjoint (insert a s) B) =
          probability E p (fun s ↦ A.erase a ⊆ s ∧ Disjoint s B) := by
        apply probability_congr
        intro s hs
        have he : A ⊆ insert a s ↔ A.erase a ⊆ s := by
          constructor
          · intro h x hx
            rcases mem_insert.mp (h (mem_of_mem_erase hx)) with hh | hh
            · exact ((mem_erase.mp hx).1 hh).elim
            · exact hh
          · intro h x hx
            by_cases hh : x = a
            · exact mem_insert.mpr (Or.inl hh)
            · exact mem_insert.mpr (Or.inr (h (mem_erase.mpr ⟨hh, hx⟩)))
        simp [haB, he]
      rw [probability_insert ha, h₀, h₁, ih _ _ (sub_erase A hA) hBE hAB', mul_zero, zero_add]
      have hc : A.card = (A.erase a).card + 1 := by
        rw [card_erase_of_mem haA]
        have := card_pos.mpr ⟨a, haA⟩
        omega
      rw [hc, pow_succ]
      ring
    · have hAE := sub_of_not A hA haA
      by_cases haB : a ∈ B
      · have hAB' := hAB.mono_right (erase_subset a B)
        have h₀ : probability E p (fun s ↦ A ⊆ s ∧ Disjoint s B) =
            probability E p (fun s ↦ A ⊆ s ∧ Disjoint s (B.erase a)) := by
          apply probability_congr
          intro s hs
          have has : a ∉ s := fun h ↦ ha (hs h)
          have hd : Disjoint s B ↔ Disjoint s (B.erase a) := by
            rw [Finset.disjoint_left, Finset.disjoint_left]
            constructor
            · intro h x hx hh
              exact h hx (mem_of_mem_erase hh)
            · intro h x hx hh
              exact h hx (mem_erase.mpr ⟨fun he ↦ has (he ▸ hx), hh⟩)
          rw [hd]
        have h₁ : probability E p (fun s ↦ A ⊆ insert a s ∧ Disjoint (insert a s) B) = 0 := by
          unfold probability
          apply sum_eq_zero
          intro s hs
          simp [haB]
        rw [probability_insert ha, h₀, h₁, ih _ _ hAE (sub_erase B hB) hAB', mul_zero, add_zero]
        have hc : B.card = (B.erase a).card + 1 := by
          rw [card_erase_of_mem haB]
          have := card_pos.mpr ⟨a, haB⟩
          omega
        rw [hc, pow_succ]
        ring
      · have hBE := sub_of_not B hB haB
        have h₁ : probability E p (fun s ↦ A ⊆ insert a s ∧ Disjoint (insert a s) B) =
            probability E p (fun s ↦ A ⊆ s ∧ Disjoint s B) := by
          apply probability_congr
          intro s hs
          have he : A ⊆ insert a s ↔ A ⊆ s := by
            constructor
            · intro h x hx
              rcases mem_insert.mp (h hx) with hh | hh
              · exact (haA (hh ▸ hx)).elim
              · exact hh
            · exact fun h ↦ h.trans (subset_insert ..)
          simp [he, haB]
        rw [probability_insert ha, h₁, ih _ _ hAE hBE hAB]
        ring

private lemma probability_parameter_mono {α : Type*} (E : Finset α) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (P : Finset α → Prop)
    (hP : ∀ s t, s ⊆ t → P s → P t) : probability E p P ≤ probability E q P := by
  classical
  exact SimpleGraph.monotone_upSetPoly E P (fun hst ↦ hP _ _ hst)
    ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩ hpq

open scoped Classical in
private lemma union_probability {α : Type*} (E : Finset α) (p q : ℝ) (P : Finset α → Prop) :
    expectation E p (fun s ↦ probability E q (fun t ↦ P (s ∪ t))) =
      probability E (p + q - p * q) P := by
  classical
  have he : (fun s ↦ probability E q (fun t ↦ P (s ∪ t))) =
      (fun s ↦ expectation E q (fun t ↦ if P (s ∪ t) then (1 : ℝ) else 0)) := by
    funext s
    exact (expectation_indicator E q (fun t ↦ P (s ∪ t))).symm
  rw [he, union_expectation E p q (fun t ↦ if P t then (1 : ℝ) else 0)]
  exact expectation_indicator E (p + q - p * q) P

private lemma expectation_lower_of_good {α : Type*} (E : Finset α) {p b c : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (Bad : Finset α → Prop) (f : Finset α → ℝ)
    (hbad : probability E p Bad ≤ b)
    (hzero : ∀ s ⊆ E, 0 ≤ f s)
    (hgood : ∀ s ⊆ E, ¬ Bad s → 1 - c ≤ f s) :
    1 - c - b ≤ expectation E p f := by
  classical
  have hpoint : ∀ s ⊆ E, (1 - c) - (if Bad s then (1 : ℝ) else 0) ≤ f s := by
    intro s hs
    by_cases hb : Bad s
    · simp only [hb, ↓reduceIte]
      linarith [hzero s hs]
    · simpa [hb] using hgood s hs hb
  have hexp := expectation_mono E hp hp' hpoint
  have he : expectation E p (fun s ↦ (1 - c) - (if Bad s then (1 : ℝ) else 0)) =
      1 - c - probability E p Bad := by
    unfold expectation probability
    simp only [mul_sub, sum_sub_distrib, mul_one, ← sum_mul, sum_weight, one_mul]
    apply congrArg ((1 - c) - ·)
    apply sum_congr rfl
    intro s hs
    by_cases hb : Bad s <;> simp [hb]
  rw [he] at hexp
  exact (sub_le_sub_left hbad _).trans hexp

open scoped Classical in
private lemma probability_restrict {α : Type*} (E D : Finset α) (p : ℝ) (hD : D ⊆ E)
    (P : Finset α → Prop) :
    probability E p (fun s ↦ P (s ∩ D)) = probability D p P := by
  classical
  induction E using Finset.induction_on generalizing D P with
  | empty =>
    have : D = ∅ := subset_empty.mp hD
    subst D
    simp [probability, weight]
  | @insert a E ha ih =>
    by_cases haD : a ∈ D
    · have hDE : D.erase a ⊆ E := by
        intro x hx
        rcases mem_insert.mp (hD (mem_of_mem_erase hx)) with hh | hh
        · exact ((mem_erase.mp hx).1 hh).elim
        · exact hh
      rw [probability_insert ha]
      have h₀ : probability E p (fun s ↦ P (s ∩ D)) =
          probability (D.erase a) p P := by
        rw [← ih (D.erase a) hDE P]
        apply probability_congr
        intro s hs
        have has : a ∉ s := fun hh ↦ ha (hs hh)
        have he : s ∩ D = s ∩ D.erase a := by
          ext x
          simp only [mem_inter, mem_erase]
          constructor
          · rintro ⟨hx, hD'⟩
            exact ⟨hx, fun hh ↦ has (hh ▸ hx), hD'⟩
          · exact fun hh ↦ ⟨hh.1, hh.2.2⟩
        rw [he]
      have h₁ : probability E p (fun s ↦ P (insert a s ∩ D)) =
          probability (D.erase a) p (fun s ↦ P (insert a s)) := by
        rw [← ih (D.erase a) hDE (fun s ↦ P (insert a s))]
        apply probability_congr
        intro s hs
        have he : insert a s ∩ D = insert a (s ∩ D.erase a) := by
          ext x
          by_cases hx : x = a <;> simp [hx, haD]
        rw [he]
      rw [h₀, h₁, ← probability_insert (notMem_erase a D), insert_erase haD]
    · have hDE : D ⊆ E := by
        intro x hx
        rcases mem_insert.mp (hD hx) with hh | hh
        · exact (haD (hh ▸ hx)).elim
        · exact hh
      rw [probability_insert ha]
      have he : (fun s ↦ P (insert a s ∩ D)) = (fun s ↦ P (s ∩ D)) := by
        funext s
        congr 1
        ext x
        by_cases hx : x = a <;> simp [hx, haD]
      rw [he, ih D hDE P]
      ring

private lemma probability_host_mono {α : Type*} (E D : Finset α) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hD : D ⊆ E) (P : Finset α → Prop)
    (hP : ∀ s t, s ⊆ t → P s → P t) : probability D p P ≤ probability E p P := by
  classical
  rw [← probability_restrict E D p hD P]
  exact probability_mono E hp hp' (fun s hs ↦ hP _ _ inter_subset_left)

end IndependentEdges

section EdgeSets


private noncomputable def graph {V : Type*} (E : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

private def LongCycle {V : Type*} (E : Finset (Sym2 V)) (L : ℝ) : Prop :=
  ∃ v, ∃ c : (graph E).Walk v v, c.IsCycle ∧ L ≤ (c.length : ℝ)

private lemma longCycle_mono {V : Type*} {E F : Finset (Sym2 V)} (hEF : E ⊆ F) {L : ℝ}
    (h : LongCycle E L) : LongCycle F L := by
  obtain ⟨v, c, hc, hl⟩ := h
  have hG : graph E ≤ graph F := SimpleGraph.fromEdgeSet_mono hEF
  exact ⟨v, c.mapLe hG, hc.mapLe hG, by simpa using hl⟩

private lemma longCycle_threshold_mono {V : Type*} {E : Finset (Sym2 V)} {L M : ℝ} (hLM : L ≤ M)
    (h : LongCycle E M) : LongCycle E L := by
  obtain ⟨v, c, hc, hlen⟩ := h
  exact ⟨v, c, hc, hLM.trans hlen⟩

private noncomputable def neighbours {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (v : V) : Finset V := by
  classical
  exact univ.filter (fun w ↦ s(v, w) ∈ E ∧ v ≠ w)

private lemma mem_neighbours {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (v w : V) :
    w ∈ neighbours E v ↔ s(v, w) ∈ E ∧ v ≠ w := by
  classical
  simp [neighbours]

private noncomputable def star {V : Type*} (v : V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact S.image (fun w ↦ s(v, w))

private lemma star_card {V : Type*} (v : V) (S : Finset V) : (star v S).card = S.card := by
  classical
  apply card_image_iff.mpr
  intro u hu w hw he
  rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact h₂.trans h₁

private lemma star_subset {V : Type*} [Fintype V] {E : Finset (Sym2 V)} {v : V} {S : Finset V}
    (h : S ⊆ neighbours E v) : star v S ⊆ E := by
  classical
  intro e he
  obtain ⟨w, hw, rfl⟩ := mem_image.mp he
  exact ((mem_neighbours E v w).mp (h hw)).1

private lemma sum_neighbours_le_twice {V : Type*} [Fintype V] (E : Finset (Sym2 V)) :
    ∑ v, (neighbours E v).card ≤ 2 * E.card := by
  classical
  let A : V → Finset (Sym2 V) := fun v ↦ E.filter (fun e ↦ v ∈ e)
  have hpoint : ∀ v, (neighbours E v).card ≤ (A v).card := by
    intro v
    rw [← star_card v (neighbours E v)]
    apply card_le_card
    intro e he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨((mem_neighbours E v w).mp hw).1, Sym2.mem_mk_left v w⟩
  calc
    ∑ v, (neighbours E v).card ≤ ∑ v, (A v).card := sum_le_sum fun v _ ↦ hpoint v
    _ = ∑ e ∈ E, (univ.filter (fun v ↦ v ∈ e)).card := by
      simp only [A, card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ ∑ _e ∈ E, (2 : ℕ) := by
      apply sum_le_sum
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hsub : univ.filter (fun v ↦ v ∈ s(a, b)) ⊆ {a, b} := by
          intro x hx
          simpa using (mem_filter.mp hx).2
        have hc : ({a, b} : Finset V).card ≤ 2 := by
          have := card_insert_le a ({b} : Finset V)
          simpa using this
        exact (card_le_card hsub).trans hc
    _ = 2 * E.card := by simp [Nat.mul_comm]

open scoped Classical in
private lemma neighbours_sdiff_card {V : Type*} [Fintype V] {E Q : Finset (Sym2 V)} (v : V) :
    (neighbours E v).card ≤ (neighbours (E \ Q) v).card + (neighbours Q v).card := by
  classical
  have h : neighbours E v ⊆ neighbours (E \ Q) v ∪ neighbours Q v := by
    intro w hw
    have ⟨he, hn⟩ := (mem_neighbours E v w).mp hw
    by_cases hQ : s(v, w) ∈ Q
    · exact mem_union_right _ ((mem_neighbours Q v w).mpr ⟨hQ, hn⟩)
    · exact mem_union_left _ ((mem_neighbours (E \ Q) v w).mpr ⟨mem_sdiff.mpr ⟨he, hQ⟩, hn⟩)
  exact (card_le_card h).trans (card_union_le _ _)

private lemma sparsify {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (k : ℕ)
    (hdeg : ∀ v, k ≤ (neighbours E v).card) :
    ∃ D ⊆ E, D.card ≤ k * Fintype.card V ∧ ∀ v, k ≤ (neighbours D v).card := by
  classical
  have hchoose : ∀ v, ∃ S ⊆ neighbours E v, S.card = k := fun v ↦ exists_subset_card_eq (hdeg v)
  choose S hS hSc using hchoose
  let D := univ.biUnion (fun v ↦ star v (S v))
  refine ⟨D, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨v, hv, he⟩ := mem_biUnion.mp he
    exact star_subset (hS v) he
  · calc
      D.card ≤ ∑ v, (star v (S v)).card := card_biUnion_le
      _ = k * Fintype.card V := by simp [star_card, hSc, Nat.mul_comm]
  · intro v
    rw [← hSc v]
    apply card_le_card
    intro w hw
    have hn := ((mem_neighbours E v w).mp (hS v hw)).2
    apply (mem_neighbours D v w).mpr
    exact ⟨mem_biUnion.mpr ⟨v, mem_univ v, mem_image.mpr ⟨w, hw, rfl⟩⟩, hn⟩

end EdgeSets

section FiniteIntervals

private lemma rank_lower (S : Finset ℕ) (i : Fin S.card) :
    (S.filter (fun x ↦ x ≤ S.orderEmbOfFin rfl i)).card = i.val + 1 := by
  classical
  let f := S.orderEmbOfFin rfl
  have he : S.filter (fun x ↦ x ≤ f i) = (Iic i).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hS, hle⟩ := mem_filter.mp hx
      have hex : ∃ j, f j = x := by
        have : x ∈ Set.range f := by rw [show Set.range f = S from S.range_orderEmbOfFin rfl]; exact hS
        exact this
      obtain ⟨j, rfl⟩ := hex
      exact mem_image.mpr ⟨j, mem_Iic.mpr (f.le_iff_le.mp hle), rfl⟩
    · rintro hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl j, f.monotone (mem_Iic.mp hj)⟩
  rw [he, card_image_of_injective _ f.injective, Fin.card_Iic]

private lemma rank_upper (S : Finset ℕ) (i : Fin S.card) :
    (S.filter (fun x ↦ S.orderEmbOfFin rfl i ≤ x)).card = S.card - i.val := by
  classical
  let f := S.orderEmbOfFin rfl
  have he : S.filter (fun x ↦ f i ≤ x) = (Ici i).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hS, hle⟩ := mem_filter.mp hx
      have hex : ∃ j, f j = x := by
        have : x ∈ Set.range f := by rw [show Set.range f = S from S.range_orderEmbOfFin rfl]; exact hS
        exact this
      obtain ⟨j, rfl⟩ := hex
      exact mem_image.mpr ⟨j, mem_Ici.mpr (f.le_iff_le.mp hle), rfl⟩
    · rintro hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl j, f.monotone (mem_Ici.mp hj)⟩
  rw [he, card_image_of_injective _ f.injective, Fin.card_Ici]

private lemma spread (S : Finset ℕ) {d : ℕ} (hd : 0 < d) (hc : 2 * d ≤ S.card) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≤ b ∧
      (S.filter (fun x ↦ x ≤ a)).card = d ∧
      (S.filter (fun x ↦ b ≤ x)).card = d ∧
      S.card - 2 * d + 1 ≤ b - a := by
  classical
  let f := S.orderEmbOfFin rfl
  let i : Fin S.card := ⟨d - 1, by omega⟩
  let j : Fin S.card := ⟨S.card - d, by omega⟩
  have hi_val : i.val = d - 1 := rfl
  have hj_val : j.val = S.card - d := rfl
  have hij : i ≤ j := by change i.val ≤ j.val; omega
  have hlow : (S.filter (fun x ↦ x ≤ f i)).card = d := by
    rw [rank_lower]
    omega
  have hhigh : (S.filter (fun x ↦ f j ≤ x)).card = d := by
    rw [rank_upper]
    omega
  have hgap : j.val - i.val ≤ f j - f i := by
    let g : Fin (j.val - i.val + 1) → ℕ := fun l ↦ f ⟨i.val + l.val, by omega⟩
    have hg : Set.MapsTo g (↑(univ : Finset (Fin (j.val - i.val + 1)))) (Icc (f i) (f j)) := by
      intro l hl
      apply mem_Icc.mpr
      exact ⟨f.monotone (by change i.val ≤ i.val + l.val; omega),
        f.monotone (by change i.val + l.val ≤ j.val; have := l.isLt; omega)⟩
    have hi : Function.Injective g := by
      intro l r he
      have h := congrArg Fin.val (f.injective he)
      apply Fin.ext
      dsimp [g] at h
      omega
    have ht := card_le_card_of_injOn (s := univ) g hg hi.injOn
    simp only [card_univ, Fintype.card_fin, Nat.card_Icc] at ht
    have hle := f.monotone hij
    omega
  refine ⟨f i, f j, S.orderEmbOfFin_mem rfl i, S.orderEmbOfFin_mem rfl j,
    f.monotone hij, hlow, hhigh, ?_⟩
  omega

private lemma separated_range (S : Finset ℕ) (a : ℕ → ℕ) (d : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → a x + d ≤ a y)
    (hS : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, d * (S.card - 1) ≤ a y - a x := by
  classical
  let f := S.orderEmbOfFin rfl
  have hn : 0 < S.card := card_pos.mpr hS
  let z : Fin S.card := ⟨0, hn⟩
  have hbound : ∀ (j : ℕ) (hj : j < S.card), a (f z) + d * j ≤ a (f ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero => intro hj; simp [z]
    | succ j ih =>
      intro hj
      have hj' : j < S.card := by omega
      have hi := ih hj'
      have hs := h (f ⟨j, hj'⟩) (S.orderEmbOfFin_mem rfl _)
        (f ⟨j + 1, hj⟩) (S.orderEmbOfFin_mem rfl _)
        (f.strictMono (by change j < j + 1; omega))
      nlinarith
  let l : Fin S.card := ⟨S.card - 1, by omega⟩
  have hl := hbound l.val l.isLt
  refine ⟨f z, S.orderEmbOfFin_mem rfl _, f l, S.orderEmbOfFin_mem rfl _, ?_⟩
  dsimp [l] at hl
  change d * (S.card - 1) ≤ a (f ⟨S.card - 1, _⟩) - a (f z)
  omega

private lemma close_pair (S : Finset ℕ) (a : ℕ → ℕ) {d B : ℕ}
    (hS : S.Nonempty) (hcard : B < d * (S.card - 1))
    (hbound : ∀ x ∈ S, ∀ y ∈ S, a y ≤ a x + B) :
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ a y ≤ a x + d := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨x, hx, y, hy, hh⟩ := separated_range S a d
    (fun x hx y hy hxy ↦ (hn x hx y hy hxy).le) hS
  have hb := hbound x hx y hy
  omega

open scoped Classical in
private lemma close_pair_map {V : Type*} (S : Finset V) (h a : V → ℕ) {d B : ℕ}
    (hS : S.Nonempty) (hi : Set.InjOn h S)
    (hcard : B < d * (S.card - 1))
    (hbound : ∀ x ∈ S, ∀ y ∈ S, a y ≤ a x + B) :
    ∃ x ∈ S, ∃ y ∈ S, h x < h y ∧ a y ≤ a x + d := by
  classical
  obtain ⟨v, hv⟩ := hS
  let f : ℕ → V := fun j ↦ if hj : ∃ x ∈ S, h x = j then Classical.choose hj else v
  have hf : ∀ j ∈ S.image h, f j ∈ S ∧ h (f j) = j := by
    intro j hj
    have hex : ∃ x ∈ S, h x = j := mem_image.mp hj
    simpa [f, hex] using Classical.choose_spec hex
  have hc : (S.image h).card = S.card := card_image_iff.mpr hi
  obtain ⟨i, hi', j, hj', hij, hclose⟩ := close_pair (S.image h) (fun i ↦ a (f i))
    ⟨h v, mem_image.mpr ⟨v, hv, rfl⟩⟩ (by simpa [hc] using hcard)
    (fun i hi' j hj' ↦ hbound _ (hf i hi').1 _ (hf j hj').1)
  refine ⟨f i, (hf i hi').1, f j, (hf j hj').1, ?_, hclose⟩
  simpa [(hf i hi').2, (hf j hj').2] using hij

end FiniteIntervals

section EdgeSets


open scoped Classical in
private lemma first_hits_bound {V : Type*} [Fintype V] (E : Finset (Sym2 V)) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (v : V) (S : Finset V) (hS : S ⊆ neighbours E v) (d : ℕ) (hd : d ≤ S.card) :
    probability E p (fun s ↦ ∃ w ∈ S, s(v, w) ∈ s) ≥
      1 - (1 - p) ^ d := by
  classical
  have hneg : (fun s : Finset (Sym2 V) ↦ ¬ ∃ w ∈ S, s(v, w) ∈ s) =
      (fun s ↦ Disjoint s (star v S)) := by
    funext s
    apply propext
    constructor
    · intro h
      apply Finset.disjoint_left.mpr
      intro e he hs
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hs
      exact h ⟨w, hw, he⟩
    · rintro h ⟨w, hw, he⟩
      exact Finset.disjoint_left.mp h he (mem_image.mpr ⟨w, hw, rfl⟩)
  have he := probability_compl E p (fun s ↦ ∃ w ∈ S, s(v, w) ∈ s)
  rw [hneg, probability_avoid (star_subset hS), star_card] at he
  have hpow : (1 - p) ^ S.card ≤ (1 - p) ^ d :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hd
  linarith

end EdgeSets

-- Use the existing subtype carrier so the private projections and methods need no new namespace.
private abbrev RootedForest (V : Type*) :=
  { data : (V → V) × (V → ℕ) //
    (∀ v, data.1 v = v ↔ data.2 v = 0) ∧
      (∀ v, data.1 v ≠ v → data.2 (data.1 v) + 1 = data.2 v) }

private abbrev _root_.Subtype.parent {V : Type*} (F : RootedForest V) : V → V := F.val.1

private abbrev _root_.Subtype.depth {V : Type*} (F : RootedForest V) : V → ℕ := F.val.2

private lemma _root_.Subtype.root {V : Type*} (F : RootedForest V) (v : V) :
    F.parent v = v ↔ F.depth v = 0 := F.property.1 v

private lemma _root_.Subtype.step {V : Type*} (F : RootedForest V) (v : V) (h : F.parent v ≠ v) :
    F.depth (F.parent v) + 1 = F.depth v := F.property.2 v h

section RootedForest

private def _root_.Subtype.Anc {V : Type*} (F : RootedForest V) (u v : V) : Prop :=
  ∃ i : ℕ, F.depth u + i = F.depth v ∧ (F.parent^[i]) v = u

private lemma _root_.Subtype.anc_refl {V : Type*} (F : RootedForest V) (v : V) : F.Anc v v :=
  ⟨0, by omega, rfl⟩

private lemma _root_.Subtype.depth_parent {V : Type*} (F : RootedForest V) (v : V) :
    F.depth (F.parent v) = F.depth v - 1 := by
  by_cases h : F.parent v = v
  · simp [h, (F.root v).mp h]
  · have := F.step v h
    omega

private lemma _root_.Subtype.depth_iterate {V : Type*} (F : RootedForest V) (v : V) (i : ℕ) :
    F.depth ((F.parent^[i]) v) = F.depth v - i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', F.depth_parent, ih]
    omega

private lemma _root_.Subtype.anc_iterate {V : Type*} (F : RootedForest V) (v : V) {i : ℕ} (hi : i ≤ F.depth v) :
    F.Anc ((F.parent^[i]) v) v := by
  exact ⟨i, by rw [F.depth_iterate]; omega, rfl⟩

private lemma _root_.Subtype.anc_depth_le {V : Type*} (F : RootedForest V) {u v : V} (h : F.Anc u v) :
    F.depth u ≤ F.depth v := by
  obtain ⟨i, hi, _⟩ := h
  omega

private lemma _root_.Subtype.anc_iff {V : Type*} (F : RootedForest V) (u v : V) :
    F.Anc u v ↔ F.depth u ≤ F.depth v ∧
      (F.parent^[F.depth v - F.depth u]) v = u := by
  constructor
  · rintro ⟨i, hd, hi⟩
    have he : F.depth v - F.depth u = i := by omega
    exact ⟨by omega, he ▸ hi⟩
  · rintro ⟨hd, hi⟩
    exact ⟨_, by omega, hi⟩

private lemma _root_.Subtype.anc_trans {V : Type*} (F : RootedForest V) {u v w : V}
    (huv : F.Anc u v) (hvw : F.Anc v w) : F.Anc u w := by
  obtain ⟨i, hi, hpi⟩ := huv
  obtain ⟨j, hj, hpj⟩ := hvw
  refine ⟨i + j, by omega, ?_⟩
  rw [Function.iterate_add_apply, hpj, hpi]

private lemma _root_.Subtype.anc_eq_of_depth_eq {V : Type*} (F : RootedForest V) {u v : V}
    (huv : F.Anc u v) (h : F.depth u = F.depth v) : u = v := by
  obtain ⟨_, hi⟩ := (F.anc_iff u v).mp huv
  simpa [h] using hi.symm

private lemma _root_.Subtype.anc_parent {V : Type*} (F : RootedForest V) (v : V) : F.Anc (F.parent v) v := by
  by_cases h : F.parent v = v
  · simpa [h] using F.anc_refl v
  · exact ⟨1, F.step v h, rfl⟩

private lemma _root_.Subtype.anc_parent_of_ne {V : Type*} (F : RootedForest V) {u v : V}
    (h : F.Anc u v) (hne : u ≠ v) : F.Anc u (F.parent v) := by
  obtain ⟨i, hi, hp⟩ := h
  have hip : 0 < i := by
    by_contra hn
    have : i = 0 := by omega
    subst i
    exact hne hp.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hip)
  refine ⟨j, ?_, ?_⟩
  · rw [F.depth_parent]
    omega
  · simpa only [Function.iterate_succ_apply] using hp

private lemma _root_.Subtype.ancestors_comparable {V : Type*} (F : RootedForest V) {u v w : V}
    (hu : F.Anc u w) (hv : F.Anc v w) : F.Anc u v ∨ F.Anc v u := by
  obtain ⟨i, hi, hpi⟩ := hu
  obtain ⟨j, hj, hpj⟩ := hv
  rcases le_total j i with hij | hij
  · left
    refine ⟨i - j, by omega, ?_⟩
    rw [← hpj, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hpi]
  · right
    refine ⟨j - i, by omega, ?_⟩
    rw [← hpi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hpj]

private lemma _root_.Subtype.anc_of_common_of_depth_le {V : Type*} (F : RootedForest V) {u v w : V}
    (hu : F.Anc u w) (hv : F.Anc v w) (h : F.depth u ≤ F.depth v) : F.Anc u v := by
  rcases F.ancestors_comparable hu hv with h' | h'
  · exact h'
  · have he := F.anc_eq_of_depth_eq h' (Nat.le_antisymm (F.anc_depth_le h') h)
    simpa [he] using F.anc_refl u

private lemma depth_eq_of_parent_eq {V : Type*} (F H : RootedForest V) (h : F.parent = H.parent) :
    F.depth = H.depth := by
  have hle : ∀ (F H : RootedForest V), F.parent = H.parent → ∀ v, F.depth v ≤ H.depth v := by
    intro F H h v
    generalize hn : F.depth v = n
    induction n using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases hz : F.parent v = v
      · have := (F.root v).mp hz
        omega
      · have hF := F.step v hz
        have hH := H.step v (by simpa [← h] using hz)
        have hlt : F.depth (F.parent v) < n := by omega
        have hp := ih _ hlt (F.parent v) rfl
        rw [← h] at hH
        omega
  funext v
  exact Nat.le_antisymm (hle F H h v) (hle H F h.symm v)

private lemma parent_injective {V : Type*} : Function.Injective (parent : RootedForest V → (V → V)) := by
  intro F H h
  have hd := depth_eq_of_parent_eq F H h
  exact Subtype.ext (Prod.ext h hd)

private instance {V : Type*} [Finite V] : Finite (RootedForest V) :=
  Finite.of_injective parent parent_injective

private def discrete (V : Type*) : RootedForest V :=
  ⟨(id, fun _ ↦ 0), (fun _ ↦ by simp), fun _ h ↦ (h rfl).elim⟩

private noncomputable def _root_.Subtype.attach {V : Type*} (F : RootedForest V) (u v : V)
    (hn : ¬ F.Anc u v) (hd : F.depth u ≤ F.depth v) : RootedForest V := by
  classical
  let d := F.depth v + 1 - F.depth u
  have hne : v ≠ u := by
    intro he
    exact hn (he ▸ F.anc_refl u)
  have hu : F.depth u + d = F.depth v + 1 := by dsimp [d]; omega
  have hdpos : 0 < d := by dsimp [d]; omega
  refine ⟨⟨fun x ↦ if x = u then v else F.parent x,
    fun x ↦ if F.Anc u x then F.depth x + d else F.depth x⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x = u
    · subst x
      simp only [↓reduceIte, F.anc_refl, hne, false_iff]
      omega
    · simp only [hx, ↓reduceIte]
      by_cases ha : F.Anc u x
      · have hp : F.parent x ≠ x := by
          intro hh
          have hz := (F.root x).mp hh
          have hl := F.anc_depth_le ha
          have he := F.anc_eq_of_depth_eq ha (by omega)
          exact hx he.symm
        simp only [ha, ↓reduceIte, hp, false_iff]
        omega
      · simpa only [ha, ↓reduceIte] using F.root x
  · intro x hx'
    by_cases hx : x = u
    · subst x
      simpa only [↓reduceIte, hn, F.anc_refl] using hu.symm
    · have hp : F.parent x ≠ x := by simpa [hx] using hx'
      have hs := F.step x hp
      by_cases ha : F.Anc u x
      · have hap := F.anc_parent_of_ne ha (Ne.symm hx)
        simp only [hx, ↓reduceIte, ha, hap]
        omega
      · have hap : ¬ F.Anc u (F.parent x) := fun h ↦ ha (F.anc_trans h (F.anc_parent x))
        simpa only [hx, ↓reduceIte, ha, hap] using hs

private def _root_.Subtype.Fits {V : Type*} (F : RootedForest V) (G : SimpleGraph V) : Prop :=
  ∀ v, F.parent v ≠ v → G.Adj v (F.parent v)

private lemma discrete_fits {V : Type*} (G : SimpleGraph V) : (discrete V).Fits G := by
  intro v h
  exact (h rfl).elim

private lemma _root_.Subtype.attach_fits {V : Type*} (F : RootedForest V) {G : SimpleGraph V} (hf : F.Fits G)
    {u v : V} (hn : ¬ F.Anc u v) (hd : F.depth u ≤ F.depth v) (he : G.Adj u v) :
    (F.attach u v hn hd).Fits G := by
  classical
  intro x hx
  by_cases hxu : x = u
  · subst x
    simpa [Subtype.attach, Subtype.parent] using he
  · have hp : F.parent x ≠ x := by simpa [Subtype.attach, Subtype.parent, hxu] using hx
    simpa [Subtype.attach, Subtype.parent, hxu] using hf x hp

private lemma _root_.Subtype.attach_depth_le {V : Type*} (F : RootedForest V) {u v : V}
    (hn : ¬ F.Anc u v) (hd : F.depth u ≤ F.depth v) (x : V) :
    F.depth x ≤ (F.attach u v hn hd).depth x := by
  classical
  dsimp [Subtype.attach, Subtype.depth]
  split_ifs <;> omega

private lemma _root_.Subtype.attach_depth_lt {V : Type*} (F : RootedForest V) {u v : V}
    (hn : ¬ F.Anc u v) (hd : F.depth u ≤ F.depth v) :
    F.depth u < (F.attach u v hn hd).depth u := by
  classical
  simp only [Subtype.attach, Subtype.depth, F.anc_refl, ↓reduceIte]
  change F.val.2 u ≤ F.val.2 v at hd
  omega

private lemma exists_normal {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ F : RootedForest V, F.Fits G ∧
      ∀ u v, G.Adj u v → F.Anc u v ∨ F.Anc v u := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype (RootedForest V) := Fintype.ofFinite _
  let S : Finset (RootedForest V) := univ.filter (fun F ↦ F.Fits G)
  have hS : S.Nonempty := ⟨discrete V, by simp [S, discrete_fits]⟩
  obtain ⟨F, hF, hmax⟩ := S.exists_max_image (fun F ↦ ∑ v, F.depth v) hS
  have hfit : F.Fits G := (mem_filter.mp hF).2
  refine ⟨F, hfit, ?_⟩
  intro u v he
  by_contra hn
  have h₁ : ¬ F.Anc u v := fun h ↦ hn (Or.inl h)
  have h₂ : ¬ F.Anc v u := fun h ↦ hn (Or.inr h)
  have improve : ∀ u v, ¬ F.Anc u v → F.depth u ≤ F.depth v → G.Adj u v → False := by
    intro a b hab hdep hadj
    let F' := F.attach a b hab hdep
    have hF' : F' ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact F.attach_fits hfit hab hdep hadj
    have hsum : (∑ x, F.depth x) < ∑ x, F'.depth x := by
      apply sum_lt_sum
      · intro x _
        exact F.attach_depth_le hab hdep x
      · exact ⟨a, mem_univ a, F.attach_depth_lt hab hdep⟩
    exact (not_lt_of_ge (hmax _ hF')) hsum
  rcases le_total (F.depth u) (F.depth v) with hd | hd
  · exact improve u v h₁ hd he
  · exact improve v u h₂ hd he.symm

end RootedForest

section LimitBounds

private lemma sparse_exponent_bound {n k m d : ℕ} {p τ : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hp : 0 ≤ p) (hτ : 0 < τ)
    (hm : m ≤ k * n) (hd : τ * k ≤ d)
    (hlog : Real.log (1 + 2 * p * k) ≤ p * k * τ ^ 2 / 512) :
    -p * ((d : ℝ) * d * n / (256 * k)) +
      (n : ℝ) * Real.log (1 + 2 * p * m / n) ≤ -p * k * τ ^ 2 / 512 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ (k : ℝ) * n := by exact_mod_cast hm
  have harg : 1 + 2 * p * m / n ≤ 1 + 2 * p * k := by
    have hh := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * p by positivity)
    have hdv : 2 * p * m / n ≤ 2 * p * k := by
      apply (div_le_iff₀ hn').mpr
      nlinarith only [hh]
    linarith
  have hargpos : 0 < 1 + 2 * p * m / n := by positivity
  have hlog' := (Real.log_le_log hargpos harg).trans hlog
  have hdsq : (τ * k) * (τ * k) ≤ (d : ℝ) * d := by
    exact mul_self_le_mul_self (by positivity) hd
  have hdd : p * k * τ ^ 2 * n / 256 ≤ p * ((d : ℝ) * d * n / (256 * k)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < (256 * k : ℝ) by positivity)).mpr
    have hprod := mul_le_mul_of_nonneg_left hdsq hp
    field_simp
    nlinarith only [hprod]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogmul := mul_le_mul_of_nonneg_left hlog' hn'.le
  have hnon : 0 ≤ p * k * τ ^ 2 := by positivity
  nlinarith

private lemma log_small_eventually (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ x : ℝ in atTop, Real.log (1 + 2 * x) ≤ x * τ ^ 2 / 512 := by
  have hbase : Tendsto (fun x : ℝ ↦ Real.log (1 + 2 * x) / (1 + 2 * x)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    apply hlog.comp
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop ((b - 1) / 2)] with x hx
    linarith
  have hpos : (0 : ℝ) < τ ^ 2 / 2048 := by positivity
  filter_upwards [hbase.eventually (gt_mem_nhds hpos), eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hden : 0 < 1 + 2 * x := by linarith
  have hh := (div_lt_iff₀ hden).mp hx
  have hτsq : 0 ≤ τ ^ 2 := sq_nonneg _
  nlinarith

end LimitBounds

section RootedForest


private lemma _root_.Subtype.ancestor_path {V : Type*} (F : RootedForest V) {G : SimpleGraph V} (hf : F.Fits G)
    {u v : V} (h : F.Anc u v) :
    ∃ p : G.Walk v u, p.IsPath ∧ p.length = F.depth v - F.depth u ∧
      ∀ w ∈ p.support, F.Anc u w ∧ F.Anc w v := by
  classical
  generalize hn : F.depth v = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases huv : u = v
    · subst u
      refine ⟨.nil, ?_, by simp [← hn], ?_⟩
      · simp
      · intro w hw
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
        subst w
        exact ⟨F.anc_refl v, F.anc_refl v⟩
    · have hp : F.parent v ≠ v := by
        intro hh
        have hz := (F.root v).mp hh
        have hl := F.anc_depth_le h
        exact huv (F.anc_eq_of_depth_eq h (by omega))
      have hs := F.step v hp
      obtain ⟨p, hpath, hlen, hmem⟩ := ih (F.depth (F.parent v)) (by omega)
        (F.anc_parent_of_ne h huv) rfl
      refine ⟨p.cons (hf v hp), ?_, ?_, ?_⟩
      · apply hpath.cons
        intro hv
        have hh := F.anc_depth_le (hmem v hv).2
        omega
      · simp only [SimpleGraph.Walk.length_cons, hlen]
        have hl := F.anc_depth_le (F.anc_parent_of_ne h huv)
        omega
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with hw | hw
        · subst w
          exact ⟨h, F.anc_refl v⟩
        · exact ⟨(hmem w hw).1, F.anc_trans (hmem w hw).2 (F.anc_parent v)⟩

private lemma _root_.Subtype.cycle_of_ancestor_edge {V : Type*}
    (F : RootedForest V) {G : SimpleGraph V} (hf : F.Fits G)
    {u v : V} (h : F.Anc u v) (he : G.Adj u v)
    (hd : 2 ≤ F.depth v - F.depth u) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = F.depth v - F.depth u + 1 := by
  obtain ⟨p, hpath, hlen, _⟩ := F.ancestor_path hf h
  refine ⟨p.cons he, ?_, by simp [hlen]⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · simpa using hpath
  · simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma _root_.Subtype.cycle_of_two_edges {V : Type*} (F : RootedForest V) {G : SimpleGraph V} (hf : F.Fits G)
    {a x y z : V} (hax : F.Anc a x) (hyz : F.Anc y z)
    (hax' : F.depth a < F.depth x) (hxy' : F.depth x < F.depth y)
    (he₁ : G.Adj a y) (he₂ : G.Adj x z) :
    ∃ c : G.Walk a a, c.IsCycle ∧
      c.length = (F.depth x - F.depth a) + (F.depth z - F.depth y) + 2 := by
  classical
  obtain ⟨p, hp, hlp, hmp⟩ := F.ancestor_path hf hax
  obtain ⟨q, hq, hlq, hmq⟩ := F.ancestor_path hf hyz
  have haz : a ∉ q.support := by
    intro ha
    have := F.anc_depth_le (hmq a ha).1
    omega
  have hxp : x ∉ q.support := by
    intro hx
    have := F.anc_depth_le (hmq x hx).1
    omega
  have hxa : x ≠ a := by intro h; subst a; omega
  have hqa : (q.concat he₁.symm).IsPath := by
    rw [SimpleGraph.Walk.isPath_concat]
    exact ⟨hq, haz⟩
  have hs : ((q.concat he₁.symm).cons he₂).IsPath := by
    apply hqa.cons
    simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    exact fun h ↦ h.elim hxp hxa
  have hd : p.reverse.support.tail.Disjoint ((q.concat he₁.symm).cons he₂).support.tail := by
    intro v hv₁ hv₂
    have hvp : v ∈ p.support := by
      simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using List.mem_of_mem_tail hv₁
    have hdep := F.anc_depth_le (hmp v hvp).2
    have hva : v ≠ a := by
      intro h
      subst v
      have hnod := hp.reverse.support_nodup
      have hhead : p.reverse.support.head p.reverse.support_ne_nil = a :=
        p.reverse.head_support
      have hnot := List.nodup_cons.mp (p.reverse.cons_tail_support ▸ hnod)
      exact hnot.1 hv₁
    have hvq : v ∈ q.support ∨ v = a := by
      simpa only [SimpleGraph.Walk.support_cons, List.tail_cons,
        SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] using hv₂
    rcases hvq with hvq | he
    · have := F.anc_depth_le (hmq v hvq).1
      omega
    · exact hva he
  refine ⟨p.reverse.append ((q.concat he₁.symm).cons he₂), ?_, ?_⟩
  · exact hp.reverse.isCycle_append hs hd (Or.inr (by
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat]
      omega))
  · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, hlp, hlq]
    omega

end RootedForest

section RootedForest


private noncomputable def _root_.Subtype.descendants {V : Type*} [Fintype V]
    (F : RootedForest V) (v : V) : Finset V := by
  classical
  exact univ.filter (F.Anc v)

private lemma _root_.Subtype.mem_descendants {V : Type*} [Fintype V] (F : RootedForest V) (u v : V) :
    v ∈ F.descendants u ↔ F.Anc u v := by
  classical
  simp [descendants]

private lemma _root_.Subtype.self_mem_descendants {V : Type*} [Fintype V]
    (F : RootedForest V) (v : V) : v ∈ F.descendants v :=
  (F.mem_descendants v v).mpr (F.anc_refl v)

private lemma _root_.Subtype.descendants_subset {V : Type*} [Fintype V]
    (F : RootedForest V) {u v : V} (h : F.Anc u v) :
    F.descendants v ⊆ F.descendants u := by
  intro w hw
  exact (F.mem_descendants u w).mpr (F.anc_trans h ((F.mem_descendants v w).mp hw))

private lemma _root_.Subtype.descendants_disjoint {V : Type*} [Fintype V] (F : RootedForest V) {u v : V}
    (hu : ¬ F.Anc u v) (hv : ¬ F.Anc v u) :
    Disjoint (F.descendants u) (F.descendants v) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rcases F.ancestors_comparable ((F.mem_descendants u w).mp hwu)
    ((F.mem_descendants v w).mp hwv) with h | h
  · exact hu h
  · exact hv h

private lemma _root_.Subtype.child_between {V : Type*}
    (F : RootedForest V) {u v : V} (h : F.Anc u v) (hne : u ≠ v) :
    ∃ w, F.parent w = u ∧ F.depth w = F.depth u + 1 ∧ F.Anc w v := by
  obtain ⟨i, hi, he⟩ := h
  have hip : 0 < i := by
    by_contra hn
    have : i = 0 := by omega
    subst i
    exact hne he.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hip)
  refine ⟨(F.parent^[j]) v, ?_, ?_, F.anc_iterate v (by omega)⟩
  · simpa only [Function.iterate_succ_apply'] using he
  · rw [F.depth_iterate]
    omega

private noncomputable def _root_.Subtype.rich {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v ↦ d ≤ (F.descendants v).card)

private noncomputable def _root_.Subtype.poor {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) : Finset V := by
  classical
  exact univ \ F.rich d

private lemma _root_.Subtype.mem_rich {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) (v : V) :
    v ∈ F.rich d ↔ d ≤ (F.descendants v).card := by
  classical
  simp [rich]

private lemma _root_.Subtype.mem_poor {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) (v : V) :
    v ∈ F.poor d ↔ (F.descendants v).card < d := by
  classical
  simp [poor, F.mem_rich]

private lemma _root_.Subtype.rich_ancestor {V : Type*} [Fintype V] (F : RootedForest V) {d : ℕ} {u v : V}
    (huv : F.Anc u v) (hv : v ∈ F.rich d) : u ∈ F.rich d := by
  apply (F.mem_rich d u).mpr
  exact ((F.mem_rich d v).mp hv).trans (card_le_card (F.descendants_subset huv))

private noncomputable def _root_.Subtype.richChildren {V : Type*} [Fintype V]
    (F : RootedForest V) (d : ℕ) (v : V) : Finset V := by
  classical
  exact (F.rich d).filter (fun w ↦ F.parent w = v ∧ w ≠ v)

private lemma _root_.Subtype.mem_richChildren {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) (v w : V) :
    w ∈ F.richChildren d v ↔ w ∈ F.rich d ∧ F.parent w = v ∧ w ≠ v := by
  classical
  simp [richChildren]

private lemma _root_.Subtype.richChildren_pairwise_disjoint {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) :
    (Set.univ : Set V).PairwiseDisjoint (F.richChildren d) := by
  classical
  intro u _ v _ huv
  change Disjoint (F.richChildren d u) (F.richChildren d v)
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have hu := ((F.mem_richChildren d u w).mp hwu).2.1
  have hv := ((F.mem_richChildren d v w).mp hwv).2.1
  exact huv (hu.symm.trans hv)

private lemma _root_.Subtype.sum_richChildren_le {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) :
    ∑ v ∈ F.rich d, (F.richChildren d v).card ≤ (F.rich d).card := by
  classical
  rw [← card_biUnion]
  · apply card_le_card
    intro w hw
    obtain ⟨v, _, hvw⟩ := mem_biUnion.mp hw
    exact ((F.mem_richChildren d v w).mp hvw).1
  · intro u hu v hv huv
    exact F.richChildren_pairwise_disjoint d (by trivial) (by trivial) huv

private noncomputable def _root_.Subtype.richLeaves {V : Type*} [Fintype V]
    (F : RootedForest V) (d : ℕ) : Finset V := by
  classical
  exact (F.rich d).filter (fun v ↦ F.richChildren d v = ∅)

private noncomputable def _root_.Subtype.richTerminals {V : Type*} [Fintype V]
    (F : RootedForest V) (d : ℕ) : Finset V := by
  classical
  exact (F.rich d).filter (fun v ↦ (F.richChildren d v).card ≠ 1)

private lemma _root_.Subtype.mem_richLeaves {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) (v : V) :
    v ∈ F.richLeaves d ↔ v ∈ F.rich d ∧ F.richChildren d v = ∅ := by
  classical
  simp [richLeaves]

private lemma _root_.Subtype.richLeaves_incomparable {V : Type*} [Fintype V] (F : RootedForest V) {d : ℕ} {u v : V}
    (hu : u ∈ F.richLeaves d) (hv : v ∈ F.richLeaves d) (hne : u ≠ v) :
    ¬ F.Anc u v := by
  intro h
  obtain ⟨w, hw, hd, haw⟩ := F.child_between h hne
  have hwr := F.rich_ancestor haw ((F.mem_richLeaves d v).mp hv).1
  have hwu : w ≠ u := by intro he; rw [he] at hd; omega
  have hm := (F.mem_richChildren d u w).mpr ⟨hwr, hw, hwu⟩
  rw [((F.mem_richLeaves d u).mp hu).2] at hm
  exact notMem_empty _ hm

private lemma _root_.Subtype.richLeaves_descendants_poor {V : Type*} [Fintype V]
    (F : RootedForest V) {d : ℕ} {u v : V}
    (hu : u ∈ F.richLeaves d) (hv : F.Anc u v) (hne : v ≠ u) : v ∈ F.poor d := by
  classical
  apply (F.mem_poor d v).mpr
  by_contra h
  have hvr := (F.mem_rich d v).mpr (Nat.le_of_not_gt h)
  obtain ⟨w, hw, hd, haw⟩ := F.child_between hv (Ne.symm hne)
  have hwr := F.rich_ancestor haw hvr
  have hwu : w ≠ u := by intro he; rw [he] at hd; omega
  have hm := (F.mem_richChildren d u w).mpr ⟨hwr, hw, hwu⟩
  rw [((F.mem_richLeaves d u).mp hu).2] at hm
  exact notMem_empty _ hm

private lemma _root_.Subtype.richLeaves_bound {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) :
    (d - 1) * (F.richLeaves d).card ≤ (F.poor d).card := by
  classical
  calc
    (d - 1) * (F.richLeaves d).card = ∑ u ∈ F.richLeaves d, (d - 1) := by
      simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ F.richLeaves d, ((F.descendants u).erase u).card := by
      apply sum_le_sum
      intro u hu
      rw [card_erase_of_mem (F.self_mem_descendants u)]
      exact Nat.sub_le_sub_right ((F.mem_rich d u).mp ((F.mem_richLeaves d u).mp hu).1) 1
    _ = ((F.richLeaves d).biUnion fun u ↦ (F.descendants u).erase u).card := by
      symm
      apply card_biUnion
      intro u hu v hv huv
      exact (F.descendants_disjoint (F.richLeaves_incomparable hu hv huv)
        (F.richLeaves_incomparable hv hu huv.symm)).mono (erase_subset _ _) (erase_subset _ _)
    _ ≤ (F.poor d).card := by
      apply card_le_card
      intro v hv
      obtain ⟨u, hu, hv⟩ := mem_biUnion.mp hv
      have ⟨hne, hdesc⟩ := mem_erase.mp hv
      exact F.richLeaves_descendants_poor hu ((F.mem_descendants u v).mp hdesc) hne

private lemma _root_.Subtype.richTerminals_bound {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) :
    (F.richTerminals d).card ≤ 2 * (F.richLeaves d).card := by
  classical
  have hpoint : ∀ v ∈ F.rich d,
      1 + (if v ∈ F.richTerminals d then 1 else 0) ≤
        (F.richChildren d v).card + 2 * (if v ∈ F.richLeaves d then 1 else 0) := by
    intro v hv
    by_cases hz : F.richChildren d v = ∅
    · simp [richTerminals, richLeaves, hv, hz]
    · have hp : 0 < (F.richChildren d v).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
      simp only [richTerminals, richLeaves, mem_filter, hv, true_and, hz, and_false,
        ↓reduceIte, mul_zero, add_zero]
      split_ifs <;> omega
  have hs := sum_le_sum hpoint
  have hT : (∑ v ∈ F.rich d, if v ∈ F.richTerminals d then 1 else 0) =
      (F.richTerminals d).card := by
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
    apply congrArg Finset.card
    ext v
    simp [richTerminals]
  have hL : (∑ v ∈ F.rich d, if v ∈ F.richLeaves d then 1 else 0) =
      (F.richLeaves d).card := by
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
    apply congrArg Finset.card
    ext v
    simp [richLeaves]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum, hT, hL] at hs
  have hc := F.sum_richChildren_le d
  omega

private lemma _root_.Subtype.richTerminals_bound_mul {V : Type*} [Fintype V] (F : RootedForest V) (d : ℕ) :
    (d - 1) * (F.richTerminals d).card ≤ 2 * (F.poor d).card := by
  have ht := Nat.mul_le_mul_left (d - 1) (F.richTerminals_bound d)
  have hl := Nat.mul_le_mul_left 2 (F.richLeaves_bound d)
  nlinarith

private noncomputable def _root_.Subtype.ancestorsWithin {V : Type*} [Fintype V]
    (F : RootedForest V) (b : ℕ) (w : V) : Finset V := by
  classical
  exact univ.filter (fun v ↦ F.Anc v w ∧ F.depth w - F.depth v ≤ b)

private lemma _root_.Subtype.ancestorsWithin_card {V : Type*} [Fintype V] (F : RootedForest V) (b : ℕ) (w : V) :
    (F.ancestorsWithin b w).card ≤ b + 1 := by
  classical
  let f := fun v ↦ F.depth w - F.depth v
  have hf : Set.MapsTo f (F.ancestorsWithin b w) (range (b + 1)) := by
    intro v hv
    have hh := (mem_filter.mp hv).2
    exact mem_range.mpr (by dsimp [f]; omega)
  have hi : Set.InjOn f (F.ancestorsWithin b w) := by
    intro u hu v hv he
    have hau := (mem_filter.mp hu).2.1
    have hav := (mem_filter.mp hv).2.1
    have hlu := F.anc_depth_le hau
    have hlv := F.anc_depth_le hav
    have hed : F.depth u = F.depth v := by dsimp [f] at he; omega
    have hc := F.anc_of_common_of_depth_le hau hav hed.le
    exact F.anc_eq_of_depth_eq hc hed
  simpa using card_le_card_of_injOn f hf hi

private noncomputable def _root_.Subtype.nearTerminals {V : Type*} [Fintype V]
    (F : RootedForest V) (d b : ℕ) : Finset V := by
  classical
  exact (F.richTerminals d).biUnion (F.ancestorsWithin b)

private lemma _root_.Subtype.nearTerminals_bound {V : Type*} [Fintype V] (F : RootedForest V) (d b : ℕ) :
    (F.nearTerminals d b).card ≤ (b + 1) * (F.richTerminals d).card := by
  classical
  calc
    (F.nearTerminals d b).card ≤ ∑ v ∈ F.richTerminals d, (F.ancestorsWithin b v).card :=
      card_biUnion_le
    _ ≤ ∑ _v ∈ F.richTerminals d, (b + 1) :=
      sum_le_sum fun v _ ↦ F.ancestorsWithin_card b v
    _ = (b + 1) * (F.richTerminals d).card := by simp [Nat.mul_comm]

private lemma _root_.Subtype.unique_richChild {V : Type*} [Fintype V] (F : RootedForest V) {d : ℕ} {v : V}
    (hv : v ∈ F.rich d) (ht : v ∉ F.richTerminals d) :
    ∃ w, w ∈ F.richChildren d v ∧ ∀ z ∈ F.richChildren d v, z = w := by
  classical
  have hc : (F.richChildren d v).card = 1 := by
    by_contra hc
    exact ht (mem_filter.mpr ⟨hv, hc⟩)
  obtain ⟨w, hw⟩ := card_eq_one.mp hc
  refine ⟨w, by simp [hw], ?_⟩
  intro z hz
  simpa [hw] using hz

private lemma _root_.Subtype.rich_descendant_at_depth {V : Type*} [Fintype V] (F : RootedForest V) {d b : ℕ} {v : V}
    (hv : v ∈ F.rich d) (ht : v ∉ F.nearTerminals d b) :
    ∀ j ≤ b + 1, ∃ w ∈ F.rich d, F.Anc v w ∧ F.depth w = F.depth v + j := by
  classical
  intro j hj
  induction j with
  | zero => exact ⟨v, hv, F.anc_refl v, by simp⟩
  | succ j ih =>
    obtain ⟨w, hwr, hvw, hd⟩ := ih (by omega)
    have hwt : w ∉ F.richTerminals d := by
      intro hh
      apply ht
      apply mem_biUnion.mpr
      refine ⟨w, hh, mem_filter.mpr ⟨mem_univ v, hvw, ?_⟩⟩
      omega
    obtain ⟨z, hz, _⟩ := F.unique_richChild hwr hwt
    obtain ⟨hzr, hp, hne⟩ := (F.mem_richChildren d w z).mp hz
    have hpne : F.parent z ≠ z := by simpa [hp] using hne.symm
    have hs := F.step z hpne
    rw [hp] at hs
    refine ⟨z, hzr, F.anc_trans hvw (hp ▸ F.anc_parent z), ?_⟩
    omega

private lemma _root_.Subtype.unique_rich_descendant_level {V : Type*} [Fintype V]
    (F : RootedForest V) {d b : ℕ} {v : V}
    (ht : v ∉ F.nearTerminals d b) {u w : V}
    (hu : u ∈ F.rich d) (hw : w ∈ F.rich d)
    (hvu : F.Anc v u) (hvw : F.Anc v w)
    (hd : F.depth u = F.depth w) (hb : F.depth u - F.depth v ≤ b + 1) : u = w := by
  classical
  have hlu := F.anc_depth_le hvu
  generalize hm : F.depth u - F.depth v = m
  induction m using Nat.strong_induction_on generalizing u w with
  | ind m ih =>
    by_cases huv : u = v
    · have he : w = v := F.anc_eq_of_depth_eq hvw (by simpa [huv] using hd) |>.symm
      exact huv.trans he.symm
    · have hwu : w ≠ v := by intro he; subst w; exact huv (F.anc_eq_of_depth_eq hvu hd.symm).symm
      have ha := F.anc_parent_of_ne hvu (Ne.symm huv)
      have hb' := F.anc_parent_of_ne hvw (Ne.symm hwu)
      have hpu := F.rich_ancestor (F.anc_parent u) hu
      have hpw := F.rich_ancestor (F.anc_parent w) hw
      have hsu := F.depth_parent u
      have hsw := F.depth_parent w
      have hlpu := F.anc_depth_le ha
      have hlpw := F.anc_depth_le hb'
      have hlt : F.depth v < F.depth u := by
        have hl := F.anc_depth_le hvu
        by_contra hn
        exact huv (F.anc_eq_of_depth_eq hvu (by omega)).symm
      have hep : F.parent u = F.parent w := by
        apply ih (F.depth (F.parent u) - F.depth v) (by omega) hpu hpw ha hb'
        · omega
        · omega
        · omega
        · rfl
      have hpt : F.parent u ∉ F.richTerminals d := by
        intro hh
        apply ht
        apply mem_biUnion.mpr
        refine ⟨F.parent u, hh, mem_filter.mpr ⟨mem_univ v, ha, ?_⟩⟩
        omega
      obtain ⟨z, _, hz⟩ := F.unique_richChild hpu hpt
      have hune : u ≠ F.parent u := by
        intro he
        have hh := (F.root u).mp he.symm
        have hvd := F.anc_depth_le hvu
        exact huv (F.anc_eq_of_depth_eq hvu (by omega)).symm
      have hwne : w ≠ F.parent u := by
        intro he
        rw [he] at hd
        have := F.depth_parent u
        have hpne : F.parent u ≠ u := hune.symm
        have hh := F.step u hpne
        omega
      exact (hz u ((F.mem_richChildren d (F.parent u) u).mpr ⟨hu, rfl, hune⟩)).trans
        (hz w ((F.mem_richChildren d (F.parent u) w).mpr ⟨hw, hep.symm, hwne⟩)).symm

private noncomputable def _root_.Subtype.sideVertices {V : Type*} [Fintype V]
    (F : RootedForest V) (d b : ℕ) (v : V) : Finset V := by
  classical
  exact (F.poor d).filter (fun w ↦ ∃ z ∈ F.rich d,
    F.Anc v z ∧ F.Anc z w ∧ F.depth z - F.depth v ≤ b ∧
      ∀ a ∈ F.rich d, F.Anc a w → F.depth a ≤ F.depth z)

private lemma _root_.Subtype.sideVertices_total {V : Type*} [Fintype V] (F : RootedForest V) (d b : ℕ) :
    ∑ v, (F.sideVertices d b v).card ≤ (b + 1) * (F.poor d).card := by
  classical
  have fibre : ∀ w ∈ F.poor d,
      (univ.filter (fun v ↦ w ∈ F.sideVertices d b v)).card ≤ b + 1 := by
    intro w hw
    let A := (F.rich d).filter (fun z ↦ F.Anc z w)
    by_cases hA : A.Nonempty
    · obtain ⟨a, ha, hmax⟩ := A.exists_max_image F.depth hA
      have har := (mem_filter.mp ha).1
      have haw := (mem_filter.mp ha).2
      have hsub : univ.filter (fun v ↦ w ∈ F.sideVertices d b v) ⊆
          F.ancestorsWithin b a := by
        intro v hv
        have hmem := (mem_filter.mp hv).2
        obtain ⟨z, hzr, hvz, hzw, hzdist, hdeep⟩ := (mem_filter.mp hmem).2
        have hza := F.anc_of_common_of_depth_le hzw haw (hmax _ (mem_filter.mpr ⟨hzr, hzw⟩))
        have he : z = a := F.anc_eq_of_depth_eq hza
          (Nat.le_antisymm (F.anc_depth_le hza) (hdeep a har haw))
        subst z
        exact mem_filter.mpr ⟨mem_univ v, hvz, hzdist⟩
      exact (card_le_card hsub).trans (F.ancestorsWithin_card b a)
    · have hempty : univ.filter (fun v ↦ w ∈ F.sideVertices d b v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨z, hzr, _, hzw, _⟩ := (mem_filter.mp ((mem_filter.mp hv).2)).2
        exact hA ⟨z, mem_filter.mpr ⟨hzr, hzw⟩⟩
      simp [hempty]
  have heq : (∑ v, (F.sideVertices d b v).card) =
      ∑ w ∈ F.poor d, (univ.filter (fun v ↦ w ∈ F.sideVertices d b v)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro w hw
    rw [← sum_filter]
    apply congrArg (fun s : Finset V ↦ ∑ _x ∈ s, (1 : ℕ))
    ext v
    simp [sideVertices]
  rw [heq]
  calc
    ∑ w ∈ F.poor d, (univ.filter (fun v ↦ w ∈ F.sideVertices d b v)).card
      ≤ ∑ _w ∈ F.poor d, (b + 1) := sum_le_sum fibre
    _ = (b + 1) * (F.poor d).card := by simp [Nat.mul_comm]

private lemma _root_.Subtype.ancestor_at_depth {V : Type*}
    (F : RootedForest V) {v : V} {j : ℕ} (hj : j ≤ F.depth v) :
    ∃ u, F.Anc u v ∧ F.depth u = j := by
  refine ⟨(F.parent^[F.depth v - j]) v, F.anc_iterate v (by omega), ?_⟩
  rw [F.depth_iterate]
  omega

private lemma _root_.Subtype.rich_descendants_comparable {V : Type*} [Fintype V]
    (F : RootedForest V) {d b : ℕ} {v u w : V}
    (ht : v ∉ F.nearTerminals d b) (hu : u ∈ F.rich d) (hw : w ∈ F.rich d)
    (hvu : F.Anc v u) (hvw : F.Anc v w) (hd : F.depth u ≤ F.depth w)
    (hb : F.depth u - F.depth v ≤ b + 1) : F.Anc u w := by
  obtain ⟨z, hzw, hzd⟩ := F.ancestor_at_depth hd
  have hzr := F.rich_ancestor hzw hw
  have hvz := F.anc_of_common_of_depth_le hvw hzw (by rw [hzd]; exact F.anc_depth_le hvu)
  have he := F.unique_rich_descendant_level ht hu hzr hvu hvz hzd.symm hb
  exact he ▸ hzw

private noncomputable def _root_.Subtype.richSegment {V : Type*} [Fintype V]
    (F : RootedForest V) (d b : ℕ) (v : V) : Finset V := by
  classical
  exact (F.rich d).filter (fun w ↦ F.Anc v w ∧ F.depth w - F.depth v ≤ b)

private lemma _root_.Subtype.richSegment_card {V : Type*} [Fintype V] (F : RootedForest V) {d b : ℕ} {v : V}
    (hv : v ∈ F.rich d) (ht : v ∉ F.nearTerminals d b) :
    (F.richSegment d b v).card = b + 1 := by
  classical
  obtain ⟨t, htr, hvt, htd⟩ := F.rich_descendant_at_depth hv ht b (by omega)
  have hupp : (F.richSegment d b v).card ≤ b + 1 := by
    let f := fun w ↦ F.depth w - F.depth v
    have hm : Set.MapsTo f (F.richSegment d b v) (range (b + 1)) := by
      intro w hw
      have hh := (mem_filter.mp hw).2
      exact mem_range.mpr (by dsimp [f]; omega)
    have hi : Set.InjOn f (F.richSegment d b v) := by
      intro u hu w hw he
      obtain ⟨hur, hvu, hud⟩ := mem_filter.mp hu
      obtain ⟨hwr, hvw, hwd⟩ := mem_filter.mp hw
      have hlu := F.anc_depth_le hvu
      have hlw := F.anc_depth_le hvw
      apply F.unique_rich_descendant_level ht hur hwr hvu hvw
      · dsimp [f] at he
        omega
      · omega
    simpa using card_le_card_of_injOn f hm hi
  have hlow : b + 1 ≤ (F.richSegment d b v).card := by
    let f : Fin (b + 1) → V := fun j ↦ (F.parent^[j.val]) t
    have hf : ∀ j, f j ∈ F.richSegment d b v := by
      intro j
      have hj : j.val ≤ F.depth t := by omega
      have ha := F.anc_iterate t hj
      have hz := F.depth_iterate t j.val
      have hvz := F.anc_of_common_of_depth_le hvt ha (by omega)
      exact mem_filter.mpr ⟨F.rich_ancestor ha htr, hvz, by dsimp [f]; omega⟩
    have hi : Function.Injective f := by
      intro i j he
      apply Fin.ext
      have hd := congrArg F.depth he
      dsimp [f] at hd
      rw [F.depth_iterate, F.depth_iterate] at hd
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hc := card_le_card_of_injOn (s := univ) f (fun j _ ↦ hf j) hi.injOn
    simpa using hc
  omega

private noncomputable def _root_.Subtype.belowBad {V : Type*} (F : RootedForest V) (B : Finset V)
    (b : ℕ) (v : V) : Finset V := by
  classical
  exact B.filter (fun w ↦ F.Anc v w ∧ F.depth w - F.depth v ≤ b)

private lemma _root_.Subtype.belowBad_total {V : Type*} [Fintype V] (F : RootedForest V) (B : Finset V) (b : ℕ) :
    ∑ v, (F.belowBad B b v).card ≤ (b + 1) * B.card := by
  classical
  have heq : (∑ v, (F.belowBad B b v).card) = ∑ w ∈ B, (F.ancestorsWithin b w).card := by
    simp only [belowBad, ancestorsWithin, card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [heq]
  calc
    ∑ w ∈ B, (F.ancestorsWithin b w).card ≤ ∑ _w ∈ B, (b + 1) :=
      sum_le_sum fun w _ ↦ F.ancestorsWithin_card b w
    _ = (b + 1) * B.card := by simp [Nat.mul_comm]

private lemma large_fibres_bound {V : Type*} [Fintype V] (A : V → Finset V) (a : ℕ) :
    a * (univ.filter (fun v ↦ a ≤ (A v).card)).card ≤ ∑ v, (A v).card := by
  classical
  calc
    a * (univ.filter (fun v ↦ a ≤ (A v).card)).card =
        ∑ v ∈ univ.filter (fun v ↦ a ≤ (A v).card), a := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ univ.filter (fun v ↦ a ≤ (A v).card), (A v).card :=
      sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
    _ ≤ ∑ v, (A v).card := sum_le_sum_of_subset (filter_subset ..)

private lemma _root_.Subtype.exists_good_start {V : Type*} [Fintype V] (F : RootedForest V) (B : Finset V) {k d : ℕ}
    (hd : 8 ≤ d) (hdk : d ≤ k) (hp : F.poor d ⊆ B)
    (hsmall : 128 * k * B.card < d * Fintype.card V) :
    ∃ v, v ∈ F.rich d ∧ v ∉ F.nearTerminals d (2 * k) ∧
      (F.sideVertices d (2 * k) v).card < d ∧
      (F.belowBad B d v).card < d / 2 := by
  classical
  let S := univ.filter (fun v ↦ d ≤ (F.sideVertices d (2 * k) v).card)
  let T := univ.filter (fun v ↦ d / 2 ≤ (F.belowBad B d v).card)
  have hS : d * S.card ≤ (2 * k + 1) * B.card := by
    exact (large_fibres_bound (F.sideVertices d (2 * k)) d).trans
      ((F.sideVertices_total d (2 * k)).trans (Nat.mul_le_mul_left _ (card_le_card hp)))
  have hT : (d / 2) * T.card ≤ (d + 1) * B.card :=
    (large_fibres_bound (F.belowBad B d) (d / 2)).trans (F.belowBad_total B d)
  have hnear : (d - 1) * (F.nearTerminals d (2 * k)).card ≤
      2 * (2 * k + 1) * B.card := by
    have h₁ := Nat.mul_le_mul_left (d - 1) (F.nearTerminals_bound d (2 * k))
    have h₂ := F.richTerminals_bound_mul d
    have h₃ := card_le_card hp
    nlinarith
  have hhalf : d ≤ 3 * (d / 2) := by omega
  have hT' : d * T.card ≤ 3 * (d + 1) * B.card := by nlinarith
  have hnear' : d * (F.nearTerminals d (2 * k)).card ≤
      4 * (2 * k + 1) * B.card := by
    have hdd : d ≤ 2 * (d - 1) := by omega
    nlinarith
  by_contra hn
  push Not at hn
  have hcover : univ ⊆ B ∪ F.nearTerminals d (2 * k) ∪ S ∪ T := by
    intro v hv
    by_cases hB : v ∈ B
    · simp [hB]
    have hr : v ∈ F.rich d := by
      by_contra h
      have hvp : v ∈ F.poor d := by simp [poor, h]
      exact hB (hp hvp)
    by_cases hN : v ∈ F.nearTerminals d (2 * k)
    · simp [hN]
    by_cases hSv : v ∈ S
    · simp [hSv]
    have hs : (F.sideVertices d (2 * k) v).card < d := by
      simpa [S, Nat.not_le] using hSv
    have hvT : v ∈ T := by simp [T, hn v hr hN hs]
    simp [hvT]
  have hc : Fintype.card V ≤ B.card + (F.nearTerminals d (2 * k)).card + S.card + T.card := by
    have h := card_le_card hcover
    have h₁ := card_union_le (B ∪ F.nearTerminals d (2 * k) ∪ S) T
    have h₂ := card_union_le (B ∪ F.nearTerminals d (2 * k)) S
    have h₃ := card_union_le B (F.nearTerminals d (2 * k))
    simp only [card_univ] at h
    omega
  have hm := Nat.mul_le_mul_left d hc
  have hk : 8 ≤ k := hd.trans hdk
  nlinarith

private lemma _root_.Subtype.side_or_segment {V : Type*} [Fintype V] (F : RootedForest V) {d b : ℕ} {v x y : V}
    (hx : x ∈ F.richSegment d b v)
    (hxy : F.Anc x y) (hyb : F.depth y - F.depth v ≤ b) :
    y ∈ F.richSegment d b v ∨ y ∈ F.sideVertices d b v := by
  classical
  obtain ⟨hxr, hvx, hxb⟩ := mem_filter.mp hx
  have hvy := F.anc_trans hvx hxy
  by_cases hyr : y ∈ F.rich d
  · exact Or.inl (mem_filter.mpr ⟨hyr, hvy, hyb⟩)
  · right
    let A := (F.rich d).filter (fun z ↦ F.Anc z y)
    have hA : A.Nonempty := ⟨x, mem_filter.mpr ⟨hxr, hxy⟩⟩
    obtain ⟨z, hz, hmax⟩ := A.exists_max_image F.depth hA
    obtain ⟨hzr, hzy⟩ := mem_filter.mp hz
    have hxz := F.anc_of_common_of_depth_le hxy hzy (hmax x (mem_filter.mpr ⟨hxr, hxy⟩))
    have hvz := F.anc_trans hvx hxz
    have hly := F.anc_depth_le hzy
    have hlz := F.anc_depth_le hvz
    apply mem_filter.mpr
    refine ⟨by simp [poor, hyr], z, hzr, hvz, hzy, by omega, ?_⟩
    intro a har hay
    exact hmax a (mem_filter.mpr ⟨har, hay⟩)

open scoped Classical in
private lemma _root_.Subtype.has_many_good_initial {V : Type*} [Fintype V]
    (F : RootedForest V) (B : Finset V) {k d : ℕ} {v : V}
    (hd : d ≤ 2 * k) (hv : v ∈ F.rich d)
    (ht : v ∉ F.nearTerminals d (2 * k))
    (hbad : (F.belowBad B d v).card < d / 2) :
    d / 2 ≤ ((F.richSegment d d v) \ B).card := by
  classical
  have ht' : v ∉ F.nearTerminals d d := by
    intro h
    apply ht
    obtain ⟨w, hw, hvw⟩ := mem_biUnion.mp h
    refine mem_biUnion.mpr ⟨w, hw, ?_⟩
    have hh := (mem_filter.mp hvw).2
    exact mem_filter.mpr ⟨mem_univ v, hh.1, hh.2.trans hd⟩
  have hc := F.richSegment_card hv ht'
  have hsub : (F.richSegment d d v) ∩ B ⊆ F.belowBad B d v := by
    intro w hw
    have ⟨hs, hb⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨hb, (mem_filter.mp hs).2⟩
  have hi := card_le_card hsub
  have he := card_sdiff_add_card_inter (F.richSegment d d v) B
  omega

open scoped Classical in
private lemma _root_.Subtype.ordered_neighbours {V : Type*} [Fintype V] (F : RootedForest V) {d b : ℕ} {v x : V}
    (ht : v ∉ F.nearTerminals d b) (hxr : x ∈ F.rich d) (hvx : F.Anc v x)
    (S : Finset V)
    (hS : ∀ y ∈ S, F.Anc y x ∨ y ∈ F.richSegment d b v) :
    (S.image F.depth).card = S.card := by
  classical
  apply card_image_iff.mpr
  intro a ha z hz he
  rcases hS a ha with ha' | ha'
  · rcases hS z hz with hz' | hz'
    · exact F.anc_eq_of_depth_eq (F.anc_of_common_of_depth_le ha' hz' he.le) he
    · have ⟨hzr, hvz, hzb⟩ := mem_filter.mp hz'
      have hvadep : F.depth v ≤ F.depth a := by rw [he]; exact F.anc_depth_le hvz
      have hva := F.anc_of_common_of_depth_le hvx ha' hvadep
      have har := F.rich_ancestor ha' hxr
      exact F.unique_rich_descendant_level ht har hzr hva hvz he (by omega)
  · rcases hS z hz with hz' | hz'
    · have ⟨har, hva, hab⟩ := mem_filter.mp ha'
      have hvzdep : F.depth v ≤ F.depth z := by rw [← he]; exact F.anc_depth_le hva
      have hvz := F.anc_of_common_of_depth_le hvx hz' hvzdep
      have hzr := F.rich_ancestor hz' hxr
      exact F.unique_rich_descendant_level ht har hzr hva hvz he (by omega)
    · obtain ⟨har, hva, hab⟩ := mem_filter.mp ha'
      obtain ⟨hzr, hvz, hzb⟩ := mem_filter.mp hz'
      exact F.unique_rich_descendant_level ht har hzr hva hvz he (by omega)

private noncomputable def _root_.Subtype.edges {V : Type*} [Fintype V] (F : RootedForest V) : Finset (Sym2 V) := by
  classical
  exact (univ.filter (fun v ↦ F.parent v ≠ v)).image (fun v ↦ s(v, F.parent v))

open scoped Classical in
private lemma _root_.Subtype.edges_card {V : Type*} [Fintype V] (F : RootedForest V) :
    F.edges.card = (univ.filter (fun v ↦ F.parent v ≠ v)).card := by
  classical
  apply card_image_iff.mpr
  intro u hu v hv he
  rcases Sym2.eq_iff.mp he with h | ⟨huv, hvu⟩
  · exact h.1
  · have h₁ := F.step u ((mem_filter.mp hu).2)
    have h₂ := F.step v ((mem_filter.mp hv).2)
    rw [hvu] at h₁
    rw [← huv] at h₂
    omega

private lemma _root_.Subtype.edges_subset_of_fits {V : Type*} [Fintype V] (F : RootedForest V) {E : Finset (Sym2 V)}
    (hf : F.Fits (graph E)) : F.edges ⊆ E := by
  classical
  intro e he
  obtain ⟨v, hv, rfl⟩ := mem_image.mp he
  exact (SimpleGraph.fromEdgeSet_adj _ |>.mp (hf v ((mem_filter.mp hv).2))).1

private noncomputable def parentsIn {V : Type*} [Fintype V] (E : Finset (Sym2 V)) : Finset (V → V) := by
  classical
  exact Fintype.piFinset (fun v ↦ insert v (neighbours E v))

private lemma _root_.Subtype.parent_mem_parentsIn {V : Type*} [Fintype V] (F : RootedForest V) {E : Finset (Sym2 V)}
    (hf : F.Fits (graph E)) : F.parent ∈ parentsIn E := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro v
  by_cases h : F.parent v = v
  · simp [h]
  · apply mem_insert.mpr
    right
    exact (mem_neighbours E v (F.parent v)).mpr
      ⟨(SimpleGraph.fromEdgeSet_adj _ |>.mp (hf v h)).1, Ne.symm h⟩

private noncomputable def parentWeight {V : Type*} [Fintype V] (p : ℝ) (f : V → V) : ℝ := by
  classical
  exact ∏ v, if f v = v then 1 else p

private lemma _root_.Subtype.parentWeight_eq {V : Type*} [Fintype V] (F : RootedForest V) (p : ℝ) :
    parentWeight p F.parent = p ^ F.edges.card := by
  classical
  rw [F.edges_card]
  simp [parentWeight, prod_ite]

private lemma sum_parentWeight {V : Type*} [Fintype V] (E : Finset (Sym2 V)) (p : ℝ) :
    ∑ f ∈ parentsIn E, parentWeight p f =
      ∏ v, (1 + p * (neighbours E v).card) := by
  classical
  unfold parentsIn parentWeight
  rw [← prod_univ_sum (fun v ↦ insert v (neighbours E v))
    (fun v w ↦ if w = v then (1 : ℝ) else p)]
  apply prod_congr rfl
  intro v hv
  have hn : v ∉ neighbours E v := by simp [mem_neighbours]
  rw [sum_insert hn]
  simp only [↓reduceIte]
  have he : (∑ w ∈ neighbours E v, if w = v then (1 : ℝ) else p) =
      p * (neighbours E v).card := by
    have heq : (∑ w ∈ neighbours E v, if w = v then (1 : ℝ) else p) =
        ∑ _w ∈ neighbours E v, p := by
      apply sum_congr rfl
      intro w hw
      have hwv : w ≠ v := fun he ↦ hn (he ▸ hw)
      simp [hwv]
    rw [heq]
    simp [mul_comm]
  rw [he]

private lemma parentWeight_sum_bound {V : Type*} [Fintype V] (E : Finset (Sym2 V)) {p : ℝ} (hp : 0 ≤ p)
    (hn : 0 < Fintype.card V) :
    (∑ f ∈ parentsIn E, parentWeight p f) ≤
      Real.exp ((Fintype.card V : ℝ) * Real.log
        (1 + 2 * p * E.card / Fintype.card V)) := by
  classical
  rw [sum_parentWeight]
  let n : ℝ := Fintype.card V
  let M : ℝ := 1 + 2 * p * E.card / n
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hM : 0 < M := by dsimp [M]; positivity
  have hdeg : (∑ v, (neighbours E v).card : ℝ) ≤ 2 * E.card := by
    exact_mod_cast sum_neighbours_le_twice E
  have hlog : (∑ v, Real.log (1 + p * (neighbours E v).card)) ≤ n * Real.log M := by
    have hpoint : ∀ v, Real.log (1 + p * (neighbours E v).card) ≤
        Real.log M + (1 + p * (neighbours E v).card) / M - 1 := by
      intro v
      have hz : 0 < 1 + p * (neighbours E v).card := by positivity
      have hh := Real.log_le_sub_one_of_pos (div_pos hz hM)
      rw [Real.log_div hz.ne' hM.ne'] at hh
      linarith
    have hs := sum_le_sum (s := univ) (fun v _ ↦ hpoint v)
    have he : (∑ v, (Real.log M + (1 + p * (neighbours E v).card) / M - 1)) =
        n * Real.log M + (n + p * ∑ v, (neighbours E v).card) / M - n := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div,
        ← mul_sum, mul_one, n, card_univ, Nat.cast_sum]
    rw [he] at hs
    have hsum : n + p * ∑ v, (neighbours E v).card ≤ n * M := by
      have hh := mul_le_mul_of_nonneg_left hdeg hp
      dsimp [M]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hn'.ne']
      push_cast
      nlinarith
    have hdiv := (div_le_iff₀ hM).mpr hsum
    linarith
  have he : (∏ v, (1 + p * (neighbours E v).card)) =
      Real.exp (∑ v, Real.log (1 + p * (neighbours E v).card)) := by
    rw [Real.exp_sum]
    apply prod_congr rfl
    intro v hv
    exact (Real.exp_log (by positivity)).symm
  rw [he]
  exact Real.exp_le_exp.mpr hlog

private noncomputable def _root_.Subtype.incomparableEdges {V : Type*} [Fintype V] (F : RootedForest V)
    (E : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact E.filter (fun e ↦ ∃ u v, e = s(u, v) ∧ ¬ F.Anc u v ∧ ¬ F.Anc v u)

private lemma _root_.Subtype.mem_incomparableEdges {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V)) (u v : V) :
    s(u, v) ∈ F.incomparableEdges E ↔ s(u, v) ∈ E ∧ ¬ F.Anc u v ∧ ¬ F.Anc v u := by
  classical
  simp only [incomparableEdges, mem_filter]
  constructor
  · rintro ⟨he, a, b, hab, h₁, h₂⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he, h₁, h₂⟩
    · exact ⟨he, h₂, h₁⟩
  · rintro ⟨he, h₁, h₂⟩
    exact ⟨he, u, v, rfl, h₁, h₂⟩

private lemma _root_.Subtype.incomparableEdges_subset {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V)) :
    F.incomparableEdges E ⊆ E := by
  classical
  exact filter_subset ..

private lemma _root_.Subtype.edges_disjoint_incomparable {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V)) :
    Disjoint F.edges (F.incomparableEdges E) := by
  classical
  rw [Finset.disjoint_left]
  intro e he hq
  obtain ⟨v, hv, rfl⟩ := mem_image.mp he
  exact ((F.mem_incomparableEdges E v (F.parent v)).mp hq).2.2 (F.anc_parent v)

private lemma _root_.Subtype.normal_disjoint_incomparable {V : Type*} [Fintype V]
    (F : RootedForest V) {E s : Finset (Sym2 V)}
    (hn : ∀ u v, (graph s).Adj u v → F.Anc u v ∨ F.Anc v u) :
    Disjoint s (F.incomparableEdges E) := by
  classical
  rw [Finset.disjoint_left]
  intro e he hq
  obtain ⟨u, v, rfl, huv, hvu⟩ := (mem_filter.mp hq).2
  have hne : u ≠ v := by intro h; subst v; exact huv (F.anc_refl u)
  rcases hn u v ⟨he, hne⟩ with h | h
  · exact huv h
  · exact hvu h

private noncomputable def normalForest {V : Type*} [Fintype V] (s : Finset (Sym2 V)) : RootedForest V :=
  Classical.choose (exists_normal (graph s))

private lemma normalForest_fits {V : Type*} [Fintype V] (s : Finset (Sym2 V)) :
    (normalForest s).Fits (graph s) :=
  (Classical.choose_spec (exists_normal (graph s))).1

private lemma normalForest_normal {V : Type*} [Fintype V] (s : Finset (Sym2 V)) :
    ∀ u v, (graph s).Adj u v → (normalForest s).Anc u v ∨ (normalForest s).Anc v u :=
  (Classical.choose_spec (exists_normal (graph s))).2

private lemma normalForest_fits_host {V : Type*} [Fintype V] {s E : Finset (Sym2 V)} (hs : s ⊆ E) :
    (normalForest s).Fits (graph E) := by
  intro v hv
  have hh := normalForest_fits s v hv
  exact ⟨hs hh.1, hh.2⟩

private lemma pow_one_sub_le_exp {p : ℝ} (hp : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ Real.exp (-p * m) := by
  have hb : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp) hb m
  rw [← Real.exp_nat_mul] at hpow
  convert hpow using 1
  congr 1
  ring

private lemma probability_incomparable_bound {V : Type*} [Fintype V] (E : Finset (Sym2 V)) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 0 < Fintype.card V) (A : ℝ) :
    probability E p
      (fun s ↦ A ≤ ((normalForest s).incomparableEdges E).card) ≤
      Real.exp (-p * A + (Fintype.card V : ℝ) * Real.log
        (1 + 2 * p * E.card / Fintype.card V)) := by
  classical
  let : Fintype (RootedForest V) := Fintype.ofFinite _
  let C : Finset (RootedForest V) := univ.filter
    (fun F ↦ F.Fits (graph E) ∧ A ≤ (F.incomparableEdges E).card)
  let R : RootedForest V → Finset (Sym2 V) → Prop := fun F s ↦
    F.edges ⊆ s ∧ Disjoint s (F.incomparableEdges E)
  have hmono : probability E p
      (fun s ↦ A ≤ ((normalForest s).incomparableEdges E).card) ≤
      probability E p (fun s ↦ ∃ F ∈ C, R F s) := by
    apply probability_mono E hp hp'
    intro s hs hA
    refine ⟨normalForest s, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, normalForest_fits_host hs, hA⟩
    · exact ⟨edges_subset_of_fits _ (normalForest_fits s),
        normal_disjoint_incomparable _ (normalForest_normal s)⟩
  have hterm : ∀ F ∈ C, probability E p (R F) ≤
      Real.exp (-p * A) * p ^ F.edges.card := by
    intro F hF
    have hfit := (mem_filter.mp hF).2.1
    have hA := (mem_filter.mp hF).2.2
    rw [show R F = (fun s ↦ F.edges ⊆ s ∧ Disjoint s (F.incomparableEdges E)) from rfl,
      probability_cylinder E F.edges (F.incomparableEdges E) p
        (F.edges_subset_of_fits hfit) (F.incomparableEdges_subset E) (F.edges_disjoint_incomparable E)]
    have hexp : (1 - p) ^ (F.incomparableEdges E).card ≤ Real.exp (-p * A) := by
      apply (pow_one_sub_le_exp hp' _).trans
      apply Real.exp_le_exp.mpr
      nlinarith
    nlinarith [pow_nonneg hp F.edges.card]
  have hsum : (∑ F ∈ C, p ^ F.edges.card) ≤ ∑ f ∈ parentsIn E, parentWeight p f := by
    apply sum_le_sum_of_injOn parent parent_injective.injOn
    · intro f hf
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hf
      exact F.parent_mem_parentsIn (mem_filter.mp hF).2.1
    · intro F hF
      exact (F.parentWeight_eq p).symm.le
    · intro f hf hnot
      unfold parentWeight
      exact prod_nonneg fun v _ ↦ by split_ifs <;> positivity
  calc
    probability E p (fun s ↦ A ≤ ((normalForest s).incomparableEdges E).card)
      ≤ ∑ F ∈ C, probability E p (R F) :=
        hmono.trans (probability_exists_le E C hp hp' R)
    _ ≤ ∑ F ∈ C, Real.exp (-p * A) * p ^ F.edges.card := sum_le_sum hterm
    _ = Real.exp (-p * A) * ∑ F ∈ C, p ^ F.edges.card := (mul_sum ..).symm
    _ ≤ Real.exp (-p * A) * ∑ f ∈ parentsIn E, parentWeight p f :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)
    _ ≤ Real.exp (-p * A) * Real.exp ((Fintype.card V : ℝ) * Real.log
        (1 + 2 * p * E.card / Fintype.card V)) :=
      mul_le_mul_of_nonneg_left (parentWeight_sum_bound E hp hn) (Real.exp_nonneg _)
    _ = _ := (Real.exp_add ..).symm

private noncomputable def _root_.Subtype.column {V : Type*} [Fintype V] (F : RootedForest V) (E : Finset (Sym2 V))
    (d k : ℕ) (v x : V) : Finset V := by
  classical
  exact (neighbours E x).filter (fun y ↦
    F.Anc y x ∨ (F.Anc x y ∧ y ∈ F.richSegment d (2 * k) v))

private noncomputable def _root_.Subtype.comparableNeighbours {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V))
    (x : V) : Finset V := by
  classical
  exact (neighbours E x).filter (fun y ↦ F.Anc y x ∨ F.Anc x y)

private noncomputable def _root_.Subtype.distantNeighbours {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V))
    (x : V) (L : ℕ) : Finset V := by
  classical
  exact (F.comparableNeighbours E x).filter (fun y ↦
    L ≤ F.depth x - F.depth y ∨ L ≤ F.depth y - F.depth x)

open scoped Classical in
private lemma _root_.Subtype.comparable_card {V : Type*} [Fintype V]
    (F : RootedForest V) (E Q : Finset (Sym2 V)) {x : V} {k d : ℕ}
    (hQ : F.incomparableEdges E ⊆ Q)
    (hdeg : k ≤ (neighbours E x).card)
    (hbad : (neighbours Q x).card < d) :
    k - d ≤ (F.comparableNeighbours E x).card := by
  classical
  have hs : neighbours (E \ Q) x ⊆ F.comparableNeighbours E x := by
    intro y hy
    have ⟨he, hn⟩ := (mem_neighbours (E \ Q) x y).mp hy
    have ⟨heE, heQ⟩ := mem_sdiff.mp he
    have hc : F.Anc y x ∨ F.Anc x y := by
      by_contra hh
      have ha : ¬ F.Anc x y := fun h ↦ hh (Or.inr h)
      have hb : ¬ F.Anc y x := fun h ↦ hh (Or.inl h)
      exact heQ (hQ ((F.mem_incomparableEdges E x y).mpr ⟨heE, ha, hb⟩))
    exact mem_filter.mpr ⟨(mem_neighbours E x y).mpr ⟨heE, hn⟩, hc⟩
  have hc := card_le_card hs
  have he := neighbours_sdiff_card (E := E) (Q := Q) x
  omega

private lemma _root_.Subtype.poor_has_distant {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V)) {x : V} {k d : ℕ}
    (hpoor : x ∈ F.poor d) (hd : 4 * d ≤ k)
    (hcomp : k - d ≤ (F.comparableNeighbours E x).card) :
    d ≤ (F.distantNeighbours E x (k - 4 * d)).card := by
  classical
  let A := (F.comparableNeighbours E x).filter (fun y ↦ F.Anc y x ∧ F.depth x - F.depth y < k - 4 * d)
  let D := F.descendants x
  have hA : A.card ≤ k - 4 * d := by
    let f := fun y ↦ F.depth x - F.depth y
    have hm : Set.MapsTo f A (range (k - 4 * d)) := by
      intro y hy
      exact mem_range.mpr (mem_filter.mp hy).2.2
    have hi : Set.InjOn f A := by
      intro y hy z hz he
      have hyx := (mem_filter.mp hy).2.1
      have hzx := (mem_filter.mp hz).2.1
      have h₁ := F.anc_depth_le hyx
      have h₂ := F.anc_depth_le hzx
      have hdep : F.depth y = F.depth z := by dsimp [f] at he; omega
      exact F.anc_eq_of_depth_eq (F.anc_of_common_of_depth_le hyx hzx hdep.le) hdep
    simpa using card_le_card_of_injOn f hm hi
  have hD : D.card < d := (F.mem_poor d x).mp hpoor
  have hs : F.comparableNeighbours E x ⊆ A ∪ D ∪ F.distantNeighbours E x (k - 4 * d) := by
    intro y hy
    rcases (mem_filter.mp hy).2 with ha | hd'
    · by_cases hdist : k - 4 * d ≤ F.depth x - F.depth y
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, Or.inl hdist⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy, ha, by omega⟩))
    · exact mem_union_left _ (mem_union_right _ ((F.mem_descendants x y).mpr hd'))
  have hc := card_le_card hs
  have hu := card_union_le (A ∪ D) (F.distantNeighbours E x (k - 4 * d))
  have hu' := card_union_le A D
  omega

private lemma _root_.Subtype.column_card {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V)) {x v : V} {k d : ℕ}
    (hxr : x ∈ F.richSegment d d v) (hd : 8 * d ≤ k)
    (hside : (F.sideVertices d (2 * k) v).card < d)
    (hdist : (F.distantNeighbours E x (k - 4 * d)).card < d)
    (hcomp : k - d ≤ (F.comparableNeighbours E x).card) :
    k - 3 * d ≤ (F.column E d k v x).card := by
  classical
  obtain ⟨hr, hvx, hxd⟩ := mem_filter.mp hxr
  have hx2 : x ∈ F.richSegment d (2 * k) v := mem_filter.mpr ⟨hr, hvx, by omega⟩
  have hs : F.comparableNeighbours E x ⊆ F.column E d k v x ∪
      F.sideVertices d (2 * k) v ∪ F.distantNeighbours E x (k - 4 * d) := by
    intro y hy
    obtain ⟨hyE, hc⟩ := mem_filter.mp hy
    rcases hc with ha | ha
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hyE, Or.inl ha⟩))
    · by_cases hfar : k - 4 * d ≤ F.depth y - F.depth x
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, Or.inr hfar⟩)
      · have hlx := F.anc_depth_le hvx
        have hly := F.anc_depth_le ha
        have hyb : F.depth y - F.depth v ≤ 2 * k := by omega
        rcases F.side_or_segment hx2 ha hyb with hs | hs
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hyE, Or.inr ⟨ha, hs⟩⟩))
        · exact mem_union_left _ (mem_union_right _ hs)
  have hc := card_le_card hs
  have h₁ := card_union_le (F.column E d k v x ∪ F.sideVertices d (2 * k) v)
    (F.distantNeighbours E x (k - 4 * d))
  have h₂ := card_union_le (F.column E d k v x) (F.sideVertices d (2 * k) v)
  omega

open scoped Classical in
private lemma _root_.Subtype.column_ends {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V)) {x v : V} {k d : ℕ}
    (hd : 0 < d) (hk : 8 * d ≤ k)
    (ht : v ∉ F.nearTerminals d (2 * k))
    (hx : x ∈ F.richSegment d d v)
    (hc : k - 3 * d ≤ (F.column E d k v x).card) :
    ∃ a b : ℕ,
      a ∈ (F.column E d k v x).image F.depth ∧
      b ∈ (F.column E d k v x).image F.depth ∧
      a ≤ b ∧ k - 5 * d ≤ b - a ∧
      ((F.column E d k v x).filter (fun y ↦ F.depth y ≤ a)).card = d ∧
      ((F.column E d k v x).filter (fun y ↦ b ≤ F.depth y)).card = d := by
  classical
  have ⟨hxr, hvx, hxd⟩ := mem_filter.mp hx
  have himg : ((F.column E d k v x).image F.depth).card = (F.column E d k v x).card := by
    apply F.ordered_neighbours ht hxr hvx
    intro y hy
    rcases (mem_filter.mp hy).2 with ha | ⟨ha, hr⟩
    · exact Or.inl ha
    · exact Or.inr hr
  have hinj := card_image_iff.mp himg
  obtain ⟨a, b, ha, hb, hab, hlow, hhigh, hgap⟩ :=
    spread ((F.column E d k v x).image F.depth) hd (by omega)
  refine ⟨a, b, ha, hb, hab, by omega, ?_, ?_⟩
  · rw [filter_image, card_image_iff.mpr (hinj.mono (filter_subset ..))] at hlow
    exact hlow
  · rw [filter_image, card_image_iff.mpr (hinj.mono (filter_subset ..))] at hhigh
    exact hhigh

open scoped Classical in
private lemma _root_.Subtype.distant_edge_cycle {V : Type*} [Fintype V] (F : RootedForest V)
    {s t E : Finset (Sym2 V)} {x y : V} {L : ℕ}
    (hf : F.Fits (graph s)) (hL : 2 ≤ L)
    (hy : y ∈ F.distantNeighbours E x L) (he : s(x, y) ∈ t) :
    LongCycle (s ∪ t) L := by
  classical
  have hfit : F.Fits (graph (s ∪ t)) := by
    intro v hv
    have hh := hf v hv
    exact ⟨mem_union_left _ hh.1, hh.2⟩
  obtain ⟨hcomp, hdist⟩ := mem_filter.mp hy
  obtain ⟨hE, hac⟩ := mem_filter.mp hcomp
  have hne := ((mem_neighbours E x y).mp hE).2
  have hed : (graph (s ∪ t)).Adj x y := ⟨mem_union_right _ he, hne⟩
  rcases hac with hax | hay
  · have hle := F.anc_depth_le hax
    have hd : L ≤ F.depth x - F.depth y := by rcases hdist with h | h <;> omega
    obtain ⟨c, hcyc, hlen⟩ := F.cycle_of_ancestor_edge hfit hax hed.symm (by omega)
    refine ⟨y, c, hcyc, ?_⟩
    rw [hlen]
    exact_mod_cast (show L ≤ F.depth x - F.depth y + 1 by omega)
  · have hle := F.anc_depth_le hay
    have hd : L ≤ F.depth y - F.depth x := by rcases hdist with h | h <;> omega
    obtain ⟨c, hcyc, hlen⟩ := F.cycle_of_ancestor_edge hfit hay hed (by omega)
    refine ⟨x, c, hcyc, ?_⟩
    rw [hlen]
    exact_mod_cast (show L ≤ F.depth y - F.depth x + 1 by omega)

open scoped Classical in
private lemma _root_.Subtype.distant_probability {V : Type*} [Fintype V]
    (F : RootedForest V) {s E : Finset (Sym2 V)} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : F.Fits (graph s))
    {x : V} {L d : ℕ} (hL : 2 ≤ L)
    (hd : d ≤ (F.distantNeighbours E x L).card) :
    1 - (1 - p) ^ d ≤ probability E p
      (fun t ↦ LongCycle (s ∪ t) L) := by
  classical
  apply (first_hits_bound E hp hp' x (F.distantNeighbours E x L) ?_ d hd).trans
  · apply probability_mono E hp hp'
    intro t ht h
    obtain ⟨y, hy, he⟩ := h
    exact F.distant_edge_cycle hf hL hy he
  · exact (filter_subset ..).trans (filter_subset ..)

private def _root_.Subtype.OnLine {V : Type*} [Fintype V] (F : RootedForest V) (d b : ℕ) (v w : V) : Prop :=
  F.Anc w v ∨ w ∈ F.richSegment d b v

private lemma _root_.Subtype.onLine_comparable {V : Type*} [Fintype V] (F : RootedForest V) {d b : ℕ} {v x y : V}
    (ht : v ∉ F.nearTerminals d b) (hx : F.OnLine d b v x) (hy : F.OnLine d b v y)
    (hd : F.depth x ≤ F.depth y) : F.Anc x y := by
  classical
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact F.anc_of_common_of_depth_le hx hy hd
    · exact F.anc_trans hx (mem_filter.mp hy).2.1
  · rcases hy with hy | hy
    · have hvx := (mem_filter.mp hx).2.1
      have hxy := F.anc_trans hy hvx
      have he := F.anc_eq_of_depth_eq hxy (Nat.le_antisymm (F.anc_depth_le hxy) hd)
      simpa [he] using F.anc_refl x
    · obtain ⟨hxr, hvx, hxb⟩ := mem_filter.mp hx
      obtain ⟨hyr, hvy, hyb⟩ := mem_filter.mp hy
      exact F.rich_descendants_comparable ht hxr hyr hvx hvy hd (by omega)

private lemma _root_.Subtype.column_onLine {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V)) {d k : ℕ} {v x y : V}
    (hx : x ∈ F.richSegment d d v) (hdk : d ≤ 2 * k)
    (hy : y ∈ F.column E d k v x) : F.OnLine d (2 * k) v y := by
  classical
  obtain ⟨hxr, hvx, hxd⟩ := mem_filter.mp hx
  rcases (mem_filter.mp hy).2 with hyx | ⟨_, hyr⟩
  · rcases F.ancestors_comparable hyx hvx with hyv | hvy
    · exact Or.inl hyv
    · have h₁ := F.anc_depth_le hyx
      have h₂ := F.anc_depth_le hvy
      exact Or.inr (mem_filter.mpr ⟨F.rich_ancestor hyx hxr, hvy, by omega⟩)
  · exact Or.inr hyr

open scoped Classical in
private lemma _root_.Subtype.no_cycle_edge_distance {V : Type*} [Fintype V]
    (F : RootedForest V) {s t : Finset (Sym2 V)} {d b L : ℕ}
    {v x y : V} (hf : F.Fits (graph s))
    (ht : v ∉ F.nearTerminals d b) (hL : 2 ≤ L)
    (hno : ¬ LongCycle (s ∪ t) L)
    (hx : F.OnLine d b v x) (hy : F.OnLine d b v y)
    (he : s(x, y) ∈ t) (hne : x ≠ y) :
    F.depth x < F.depth y + L ∧ F.depth y < F.depth x + L := by
  classical
  have hfit : F.Fits (graph (s ∪ t)) := by
    intro z hz
    exact ⟨mem_union_left _ (hf z hz).1, (hf z hz).2⟩
  have hed : (graph (s ∪ t)).Adj x y := ⟨mem_union_right _ he, hne⟩
  have goal_aux : ∀ x y, F.OnLine d b v x → F.OnLine d b v y →
      (graph (s ∪ t)).Adj x y → F.depth y < F.depth x + L := by
    intro a z ha hz he'
    by_contra hn
    have hd : F.depth a ≤ F.depth z := by omega
    have haz := F.onLine_comparable ht ha hz hd
    obtain ⟨c, hc, hlen⟩ := F.cycle_of_ancestor_edge hfit haz he' (by omega)
    apply hno
    refine ⟨a, c, hc, ?_⟩
    rw [hlen]
    exact_mod_cast (show L ≤ F.depth z - F.depth a + 1 by omega)
  exact ⟨goal_aux y x hy hx hed.symm, goal_aux x y hx hy hed⟩

open scoped Classical in
private lemma _root_.Subtype.two_column_hits_cycle {V : Type*} [Fintype V]
    (F : RootedForest V) {s t E : Finset (Sym2 V)}
    {d k : ℕ} {v x y l z : V} {aₓ bₓ aᵧ : ℕ}
    (hf : F.Fits (graph s)) (hk : 16 * d ≤ k) (hd : 1 ≤ d)
    (ht : v ∉ F.nearTerminals d (2 * k))
    (hx : x ∈ F.richSegment d d v) (hy : y ∈ F.richSegment d d v)
    (hxy : F.depth x < F.depth y) (hz : z ∈ F.column E d k v x)
    (hl : l ∈ F.column E d k v y)
    (hgap : k - 5 * d ≤ bₓ - aₓ) (hclose : aᵧ ≤ aₓ + d)
    (hlo : F.depth l ≤ aᵧ) (hhi : bₓ ≤ F.depth z)
    (hel : s(y, l) ∈ t) (hez : s(x, z) ∈ t) :
    LongCycle (s ∪ t) ((k - 9 * d : ℕ) : ℝ) := by
  classical
  by_contra hno
  have hL : 2 ≤ k - 9 * d := by omega
  have hxline : F.OnLine d (2 * k) v x := Or.inr
    (mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1, by have := (mem_filter.mp hx).2.2; omega⟩)
  have hyline : F.OnLine d (2 * k) v y := Or.inr
    (mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1, by have := (mem_filter.mp hy).2.2; omega⟩)
  have hlline := F.column_onLine E hy (by omega) hl
  have hzline := F.column_onLine E hx (by omega) hz
  have hxz_ne := ((mem_neighbours E x z).mp (mem_filter.mp hz).1).2
  have hyl_ne := ((mem_neighbours E y l).mp (mem_filter.mp hl).1).2
  have hdxz := F.no_cycle_edge_distance hf ht hL hno hxline hzline hez hxz_ne
  have hdyl := F.no_cycle_edge_distance hf ht hL hno hyline hlline hel hyl_ne
  have hgap' : F.depth l + (k - 6 * d) ≤ F.depth z := by omega
  have hlx : F.depth l < F.depth x := by omega
  have hyz : F.depth y < F.depth z := by omega
  have hlxA := F.onLine_comparable ht hlline hxline hlx.le
  have hyzA := F.onLine_comparable ht hyline hzline hyz.le
  have hfit : F.Fits (graph (s ∪ t)) := by
    intro w hw
    exact ⟨mem_union_left _ (hf w hw).1, (hf w hw).2⟩
  have he₁ : (graph (s ∪ t)).Adj l y := by
    apply SimpleGraph.Adj.symm
    exact ⟨mem_union_right _ hel, hyl_ne⟩
  have he₂ : (graph (s ∪ t)).Adj x z := ⟨mem_union_right _ hez, hxz_ne⟩
  obtain ⟨c, hc, hlen⟩ := F.cycle_of_two_edges hfit hlxA hyzA hlx hxy he₁ he₂
  apply hno
  refine ⟨l, c, hc, ?_⟩
  rw [hlen]
  have h₁ := F.anc_depth_le (mem_filter.mp hx).2.1
  have h₂ := (mem_filter.mp hy).2.2
  have hh : k - 9 * d ≤ (F.depth x - F.depth l) + (F.depth z - F.depth y) + 2 := by omega
  exact_mod_cast hh

open scoped Classical in
private lemma _root_.Subtype.column_low_range {V : Type*} [Fintype V]
    (F : RootedForest V) (E : Finset (Sym2 V)) {d k : ℕ} {v x : V}
    (hx : x ∈ F.richSegment d d v) (hk : d ≤ k)
    (hdist : (F.distantNeighbours E x (k - 4 * d)).card < d)
    {a : ℕ} (ha : a ∈ (F.column E d k v x).image F.depth)
    (hcard : ((F.column E d k v x).filter (fun y ↦ F.depth y ≤ a)).card = d) :
    F.depth v < a + k ∧ a ≤ F.depth v + 2 * k := by
  classical
  have hnot : ¬ (F.column E d k v x).filter (fun y ↦ F.depth y ≤ a) ⊆
      F.distantNeighbours E x (k - 4 * d) := by
    intro h
    have := card_le_card h
    omega
  obtain ⟨y, hy, hny⟩ := not_subset.mp hnot
  obtain ⟨hyC, hya⟩ := mem_filter.mp hy
  have hycomp : y ∈ F.comparableNeighbours E x := by
    obtain ⟨hyE, hrel⟩ := mem_filter.mp hyC
    exact mem_filter.mpr ⟨hyE, hrel.imp_right And.left⟩
  have hxy : F.depth x - F.depth y < k - 4 * d := by
    by_contra hn
    exact hny (mem_filter.mpr ⟨hycomp, Or.inl (by omega)⟩)
  have hvx := F.anc_depth_le (mem_filter.mp hx).2.1
  have hxd := (mem_filter.mp hx).2.2
  constructor
  · omega
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    rcases (mem_filter.mp hz).2 with hz | ⟨_, hz⟩
    · have hzx := F.anc_depth_le hz
      omega
    · have hzv := F.anc_depth_le (mem_filter.mp hz).2.1
      have hzb := (mem_filter.mp hz).2.2
      omega

open scoped Classical in
private lemma _root_.Subtype.column_sprinkling {V : Type*} [Fintype V]
    (F : RootedForest V) {s E : Finset (Sym2 V)} {p : ℝ}
    {k d : ℕ} {v : V} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hf : F.Fits (graph s)) (hd : 16 ≤ d) (hk : 16 * d ≤ k)
    (hdk : 64 * k < d * d) (ht : v ∉ F.nearTerminals d (2 * k))
    (W : Finset V) (hW : W ⊆ F.richSegment d d v) (hWcard : d / 2 ≤ W.card)
    (hcol : ∀ x ∈ W, k - 3 * d ≤ (F.column E d k v x).card)
    (hdist : ∀ x ∈ W, (F.distantNeighbours E x (k - 4 * d)).card < d) :
    1 - 8 * (1 - p) ^ d ≤ probability E p
      (fun t ↦ LongCycle (s ∪ t) ((k - 9 * d : ℕ) : ℝ)) := by
  classical
  have hxends : ∀ x ∈ W, ∃ a b : ℕ,
      a ∈ (F.column E d k v x).image F.depth ∧
      b ∈ (F.column E d k v x).image F.depth ∧
      a ≤ b ∧ k - 5 * d ≤ b - a ∧
      ((F.column E d k v x).filter (fun y ↦ F.depth y ≤ a)).card = d ∧
      ((F.column E d k v x).filter (fun y ↦ b ≤ F.depth y)).card = d := by
    intro x hx
    exact F.column_ends E (by omega) (by omega) ht (hW hx) (hcol x hx)
  let a : V → ℕ := fun x ↦ if hx : x ∈ W then Classical.choose (hxends x hx) else 0
  let b : V → ℕ := fun x ↦ if hx : x ∈ W then Classical.choose (Classical.choose_spec (hxends x hx)) else 0
  have hab : ∀ x ∈ W,
      a x ∈ (F.column E d k v x).image F.depth ∧
      b x ∈ (F.column E d k v x).image F.depth ∧
      a x ≤ b x ∧ k - 5 * d ≤ b x - a x ∧
      ((F.column E d k v x).filter (fun y ↦ F.depth y ≤ a x)).card = d ∧
      ((F.column E d k v x).filter (fun y ↦ b x ≤ F.depth y)).card = d := by
    intro x hx
    simpa [a, b, hx] using Classical.choose_spec (Classical.choose_spec (hxends x hx))
  let A := fun x ↦ (F.column E d k v x).filter (fun y ↦ F.depth y ≤ a x)
  let B := fun x ↦ (F.column E d k v x).filter (fun y ↦ b x ≤ F.depth y)
  let success := fun (x : V) (t : Finset (Sym2 V)) ↦
    (∃ y ∈ A x, s(x, y) ∈ t) ∧ (∃ z ∈ B x, s(x, z) ∈ t)
  let fails := fun t ↦ (W.filter (fun x ↦ ¬ success x t)).card
  have probfail : ∀ x ∈ W, probability E p (fun t ↦ ¬ success x t) ≤
      2 * (1 - p) ^ d := by
    intro x hx
    have hA : A x ⊆ neighbours E x := (filter_subset ..).trans (filter_subset ..)
    have hB : B x ⊆ neighbours E x := (filter_subset ..).trans (filter_subset ..)
    have hAc : d ≤ (A x).card := (hab x hx).2.2.2.2.1.ge
    have hBc : d ≤ (B x).card := (hab x hx).2.2.2.2.2.ge
    have h₁ := first_hits_bound E hp hp' x (A x) hA d hAc
    have h₂ := first_hits_bound E hp hp' x (B x) hB d hBc
    have he : (fun t ↦ ¬ success x t) = (fun t ↦
        (¬ ∃ y ∈ A x, s(x, y) ∈ t) ∨ (¬ ∃ z ∈ B x, s(x, z) ∈ t)) := by
      funext t
      exact propext not_and_or
    rw [he]
    have h := probability_or_le E hp hp'
      (fun t ↦ ¬ ∃ y ∈ A x, s(x, y) ∈ t) (fun t ↦ ¬ ∃ z ∈ B x, s(x, z) ∈ t)
    rw [probability_compl, probability_compl] at h
    linarith
  have hmean : expectation E p (fun t ↦ (fails t : ℝ)) ≤
      2 * (1 - p) ^ d * W.card := by
    have he : (fun t ↦ (fails t : ℝ)) = (fun t ↦ ∑ x ∈ W, if ¬ success x t then (1 : ℝ) else 0) := by
      funext t
      simp only [fails, card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    rw [he, expectation_sum]
    have he' : (∑ x ∈ W, expectation E p
        (fun t ↦ if ¬ success x t then (1 : ℝ) else 0)) =
        ∑ x ∈ W, probability E p (fun t ↦ ¬ success x t) := by
      apply sum_congr rfl
      intro x hx
      exact expectation_indicator E p (fun t ↦ ¬ success x t)
    rw [he']
    have h := sum_le_sum probfail
    simpa [mul_comm] using h
  have hdet : ∀ t ⊆ E, ¬ LongCycle (s ∪ t) ((k - 9 * d : ℕ) : ℝ) →
      (W.card : ℝ) / 4 ≤ (fails t : ℝ) := by
    intro t htE hn
    by_contra hfail
    have hnf : 4 * fails t < W.card := by
      have hreal : (fails t : ℝ) < (W.card : ℝ) / 4 := lt_of_not_ge hfail
      have : (4 : ℝ) * fails t < W.card := by linarith
      exact_mod_cast this
    let C := W.filter (fun x ↦ success x t)
    have hpartition : C.card + fails t = W.card := by
      exact card_filter_add_card_filter_not _
    have hC : C.Nonempty := by
      apply card_pos.mp
      omega
    have hCcard : 3 * k < d * (C.card - 1) := by
      have hdhalf : d ≤ 2 * (d / 2) + 1 := by omega
      have hcp : 0 < C.card := card_pos.mpr hC
      have hcsub : C.card - 1 + 1 = C.card := by omega
      nlinarith
    have hinj : Set.InjOn F.depth C := by
      intro x hx y hy hdep
      have hx' := hW (mem_filter.mp hx).1
      have hy' := hW (mem_filter.mp hy).1
      exact F.unique_rich_descendant_level ht (mem_filter.mp hx').1 (mem_filter.mp hy').1
        (mem_filter.mp hx').2.1 (mem_filter.mp hy').2.1 hdep (by have := (mem_filter.mp hx').2.2; omega)
    have hbound : ∀ x ∈ C, ∀ y ∈ C, a y ≤ a x + 3 * k := by
      intro x hx y hy
      have hxW := (mem_filter.mp hx).1
      have hyW := (mem_filter.mp hy).1
      have hxrange := F.column_low_range E (hW hxW) (by omega) (hdist x hxW)
        (hab x hxW).1 (hab x hxW).2.2.2.2.1
      have hyrange := F.column_low_range E (hW hyW) (by omega) (hdist y hyW)
        (hab y hyW).1 (hab y hyW).2.2.2.2.1
      omega
    obtain ⟨x, hx, y, hy, hxy, hclose⟩ :=
      close_pair_map C F.depth a hC hinj hCcard hbound
    have hxW := (mem_filter.mp hx).1
    have hyW := (mem_filter.mp hy).1
    obtain ⟨z, hz, hez⟩ := (mem_filter.mp hx).2.2
    obtain ⟨l, hl, hel⟩ := (mem_filter.mp hy).2.1
    apply hn
    exact F.two_column_hits_cycle hf hk (by omega) ht (hW hxW) (hW hyW) hxy
      (mem_filter.mp hz).1 (mem_filter.mp hl).1 (hab x hxW).2.2.2.1 hclose
      (mem_filter.mp hl).2 (mem_filter.mp hz).2 hel hez
  have hWpos : 0 < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
  have hmark := probability_markov E hp hp' (by positivity : 0 < (W.card : ℝ) / 4)
    (fun t ↦ (fails t : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  have hmono := probability_mono E hp hp' hdet
  have hle : probability E p (fun t ↦ ¬ LongCycle (s ∪ t) ((k - 9 * d : ℕ) : ℝ)) ≤
      8 * (1 - p) ^ d := by
    apply hmono.trans (hmark.trans ?_)
    apply (div_le_iff₀ (by positivity : 0 < (W.card : ℝ) / 4)).mpr
    nlinarith
  rw [probability_compl] at hle
  linarith

open scoped Classical in
private lemma _root_.Subtype.small_incomparable_sprinkling {V : Type*} [Fintype V]
    (F : RootedForest V) {s E : Finset (Sym2 V)} {p : ℝ}
    {k d : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : F.Fits (graph s))
    (hd : 16 ≤ d) (hk : 16 * d ≤ k) (hdk : 64 * k < d * d)
    (hdegree : ∀ x, k ≤ (neighbours E x).card)
    (hsmall : 256 * k * (F.incomparableEdges E).card < d * d * Fintype.card V) :
    1 - 8 * (1 - p) ^ d ≤ probability E p
      (fun t ↦ LongCycle (s ∪ t) ((k - 9 * d : ℕ) : ℝ)) := by
  classical
  by_cases hfar : ∃ x, d ≤ (F.distantNeighbours E x (k - 4 * d)).card
  · obtain ⟨x, hx⟩ := hfar
    have h := F.distant_probability hp hp' hf (by omega : 2 ≤ k - 4 * d) hx
    have hm : probability E p (fun t ↦ LongCycle (s ∪ t) ((k - 4 * d : ℕ) : ℝ)) ≤
        probability E p (fun t ↦ LongCycle (s ∪ t) ((k - 9 * d : ℕ) : ℝ)) := by
      apply probability_mono E hp hp'
      intro t ht ht'
      apply longCycle_threshold_mono _ ht'
      exact_mod_cast (show k - 9 * d ≤ k - 4 * d by omega)
    have hnon : 0 ≤ (1 - p) ^ d := pow_nonneg (by linarith) _
    linarith
  · have hfar' : ∀ x, (F.distantNeighbours E x (k - 4 * d)).card < d := by
      intro x
      exact Nat.lt_of_not_ge (fun h ↦ hfar ⟨x, h⟩)
    let Q := F.incomparableEdges E
    let B := univ.filter (fun x ↦ d ≤ (neighbours Q x).card)
    have hB : d * B.card ≤ 2 * Q.card :=
      (large_fibres_bound (neighbours Q) d).trans (sum_neighbours_le_twice Q)
    have hBsmall : 128 * k * B.card < d * Fintype.card V := by
      have hm := Nat.mul_le_mul_left (128 * k) hB
      have hpD : 0 < d := by omega
      dsimp [Q] at hm
      nlinarith
    have hcomp : ∀ x ∉ B, k - d ≤ (F.comparableNeighbours E x).card := by
      intro x hx
      have hbad : (neighbours Q x).card < d := by simpa [B] using hx
      exact F.comparable_card E Q (by rfl) (hdegree x) hbad
    have hpoor : F.poor d ⊆ B := by
      intro x hx
      by_contra hxb
      have hh := F.poor_has_distant E hx (by omega) (hcomp x hxb)
      have hlt := hfar' x
      omega
    obtain ⟨v, hvr, hvt, hvside, hvbad⟩ :=
      F.exists_good_start B (by omega) (by omega) hpoor hBsmall
    let W := (F.richSegment d d v) \ B
    have hW : W ⊆ F.richSegment d d v := sdiff_subset
    have hWcard : d / 2 ≤ W.card := F.has_many_good_initial B (by omega) hvr hvt hvbad
    apply F.column_sprinkling hp hp' hf hd hk hdk hvt W hW hWcard
    · intro x hx
      exact F.column_card E (hW hx) (by omega) hvside (hfar' x) (hcomp x (mem_sdiff.mp hx).2)
    · intro x hx
      exact hfar' x

private lemma small_incomparable_arithmetic {k d n m : ℕ} (hk : 0 < k)
    (h : (m : ℝ) < (d : ℝ) * d * n / (256 * k)) :
    256 * k * m < d * d * n := by
  have hkpos : 0 < (256 * k : ℝ) := by positivity
  have hh := (lt_div_iff₀ hkpos).mp h
  have hh' : (256 : ℝ) * k * m < (d : ℝ) * d * n := by nlinarith only [hh]
  exact_mod_cast hh'

open scoped Classical in
private lemma finite_probability_bound {V : Type*} [Fintype V] (E : Finset (Sym2 V)) {p : ℝ} {k d : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 0 < Fintype.card V)
    (hd : 16 ≤ d) (hk : 16 * d ≤ k) (hdk : 64 * k < d * d)
    (hdegree : ∀ x, k ≤ (neighbours E x).card) :
    1 - 8 * (1 - p) ^ d -
      Real.exp (-p * ((d : ℝ) * d * Fintype.card V / (256 * k)) +
        (Fintype.card V : ℝ) * Real.log (1 + 2 * p * E.card / Fintype.card V)) ≤
      probability E (p + p - p * p)
        (fun t ↦ LongCycle t ((k - 9 * d : ℕ) : ℝ)) := by
  classical
  rw [← union_probability E p p
    (fun t ↦ LongCycle t ((k - 9 * d : ℕ) : ℝ))]
  let A : ℝ := (d : ℝ) * d * Fintype.card V / (256 * k)
  let Bad := fun s ↦ A ≤ ((normalForest s).incomparableEdges E).card
  let b := Real.exp (-p * A + (Fintype.card V : ℝ) *
    Real.log (1 + 2 * p * E.card / Fintype.card V))
  let f := fun s ↦ probability E p
    (fun t ↦ LongCycle (s ∪ t) ((k - 9 * d : ℕ) : ℝ))
  convert expectation_lower_of_good E hp hp' (c := 8 * (1 - p) ^ d)
    (b := b) ?_ Bad f ?_ ?_ ?_ using 1
  · apply congrArg (expectation E p)
    funext s
    apply probability_congr
    intro t ht
    apply iff_of_eq
    apply congrArg (fun u ↦ LongCycle u ((k - 9 * d : ℕ) : ℝ))
    ext e
    simp only [mem_union]
  · exact mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr hp') d)
  · exact probability_incomparable_bound E hp hp' hn A
  · intro s hs
    exact probability_nonneg E hp hp'
      (fun t ↦ LongCycle (s ∪ t) ((k - 9 * d : ℕ) : ℝ))
  · intro s hs hB
    apply (normalForest s).small_incomparable_sprinkling hp hp' (normalForest_fits s)
      hd hk hdk hdegree
    exact small_incomparable_arithmetic (by omega) (lt_of_not_ge hB)

open scoped Classical in
private lemma sparse_probability_bound {V : Type*} [Fintype V] (E : Finset (Sym2 V)) {p τ : ℝ} {k d : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 0 < Fintype.card V)
    (hd : 16 ≤ d) (hk : 16 * d ≤ k) (hdk : 64 * k < d * d)
    (hdegree : ∀ x, k ≤ (neighbours E x).card)
    (hm : E.card ≤ k * Fintype.card V) (hτ : 0 < τ) (hτd : τ * k ≤ d)
    (hlog : Real.log (1 + 2 * p * k) ≤ p * k * τ ^ 2 / 512) :
    1 - 8 * Real.exp (-p * k * τ) - Real.exp (-p * k * τ ^ 2 / 512) ≤
      probability E (p + p - p * p)
        (fun t ↦ LongCycle t ((k - 9 * d : ℕ) : ℝ)) := by
  have hmain := finite_probability_bound E hp hp' hn hd hk hdk hdegree
  have hpow : (1 - p) ^ d ≤ Real.exp (-p * k * τ) := by
    apply (pow_one_sub_le_exp hp' d).trans
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hτd hp]
  have hexp := Real.exp_le_exp.mpr
    (sparse_exponent_bound hn (by omega : 0 < k) hp hτ hm hτd hlog)
  linarith

end RootedForest

section EdgeSets


open scoped Classical in
private lemma uniform_probability_bound {V : Type*} [Fintype V] (E : Finset (Sym2 V)) {p τ : ℝ} {k d : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 0 < Fintype.card V)
    (hd : 16 ≤ d) (hk : 16 * d ≤ k) (hdk : 64 * k < d * d)
    (hdegree : ∀ x, k ≤ (neighbours E x).card)
    (hτ : 0 < τ) (hτd : τ * k ≤ d)
    (hlog : Real.log (1 + 2 * (p / 2) * k) ≤ (p / 2) * k * τ ^ 2 / 512) :
    1 - 8 * Real.exp (-(p / 2) * k * τ) - Real.exp (-(p / 2) * k * τ ^ 2 / 512) ≤
      probability E p (fun t ↦ LongCycle t ((k - 9 * d : ℕ) : ℝ)) := by
  classical
  obtain ⟨D, hDE, hDsize, hDdegree⟩ := sparsify E k hdegree
  have hq : 0 ≤ p / 2 := by positivity
  have hq' : p / 2 ≤ 1 := by linarith
  have hr : 0 ≤ p / 2 + p / 2 - (p / 2) * (p / 2) := by nlinarith
  have hrp : p / 2 + p / 2 - (p / 2) * (p / 2) ≤ p := by nlinarith [sq_nonneg (p / 2)]
  have h₁ := sparse_probability_bound D hq hq' hn hd hk hdk hDdegree
    hDsize hτ hτd hlog
  have h₂ := probability_parameter_mono D hr hrp hp'
    (fun t ↦ LongCycle t ((k - 9 * d : ℕ) : ℝ))
    (fun s t hst ↦ longCycle_mono hst)
  have h₃ := probability_host_mono E D hp hp' hDE
    (fun t ↦ LongCycle t ((k - 9 * d : ℕ) : ℝ))
    (fun s t hst ↦ longCycle_mono hst)
  exact h₁.trans (h₂.trans h₃)

open scoped Classical in
private lemma neighbours_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (neighbours G.edgeFinset v).card = G.degree v := by
  classical
  apply congrArg Finset.card
  ext w
  simp only [mem_neighbours, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    SimpleGraph.mem_neighborFinset]
  exact ⟨And.left, fun h ↦ ⟨h, h.ne⟩⟩

end EdgeSets

section LimitBounds

private lemma quotient_parameters {m k : ℕ} (hm : 16 ≤ m) (hk : 1024 * m * m ≤ k) :
    16 ≤ k / m ∧ 16 * (k / m) ≤ k ∧ 64 * k < (k / m) * (k / m) ∧
      (1 / (2 * (m : ℝ))) * k ≤ (k / m : ℕ) := by
  have hmpos : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hdiv := Nat.div_add_mod k m
  have hmod := Nat.mod_lt k hmpos
  have hmul : m * (k / m) ≤ k := Nat.mul_div_le k m
  have hlarge : 512 * m ≤ k / m := by
    apply (Nat.le_div_iff_mul_le hmpos).mpr
    nlinarith
  have hdpos : 0 < k / m := by nlinarith
  have hkpos : 0 < k := by nlinarith
  have hhalf : k ≤ 2 * m * (k / m) := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · have hmult := Nat.mul_le_mul_right (k / m) hlarge
    have hmult' := Nat.mul_le_mul_right 64 hhalf
    nlinarith
  · have hhalf' : (k : ℝ) ≤ 2 * (m : ℝ) * (k / m : ℕ) := by exact_mod_cast hhalf
    rw [one_div, inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity : 0 < (2 * (m : ℝ)))).mpr
    nlinarith only [hhalf']

private lemma quotient_length {m k : ℕ} {ε : ℝ} (hm : 16 ≤ m) (hε : 9 / (m : ℝ) ≤ ε) :
    (1 - ε) * (k : ℝ) ≤ ((k - 9 * (k / m) : ℕ) : ℝ) := by
  have hmpos : 0 < m := by omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hdiv := Nat.mul_div_le k m
  have hsub : 9 * (k / m) ≤ k := by nlinarith
  rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat]
  have hdiv' : (m : ℝ) * (k / m : ℕ) ≤ k := by exact_mod_cast hdiv
  have he := (div_le_iff₀ hm').mp hε
  have hk' : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hε' : 0 ≤ ε := le_trans (by positivity) hε
  have hh := mul_le_mul_of_nonneg_left hdiv' hε'
  have hhh := mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ (k / m : ℕ) by positivity)
  nlinarith

private lemma choose_denominator {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, 16 ≤ m ∧ 9 / (m : ℝ) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 16 (9 / ε))
  have hm16 : 16 < (m : ℝ) := (le_max_left ..).trans_lt hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hmε : 9 / ε < (m : ℝ) := (le_max_right ..).trans_lt hm
  refine ⟨m, by exact_mod_cast hm16.le, ?_⟩
  apply (div_le_iff₀ hmpos).mpr
  have hh := (div_lt_iff₀ hε).mp hmε
  linarith

private lemma degree_forces_nonempty {n k : ℕ} (G : SimpleGraph (Fin n))
    (hk : 0 < k) (hdeg : k ≤ graphMinimumDegree G) : 0 < n := by
  classical
  by_contra hn
  have hn' : n = 0 := by omega
  subst n
  have hg : graphMinimumDegree G = 0 := by
    unfold graphMinimumDegree
    exact G.minDegree_of_subsingleton
  omega

private lemma half_degree_tendsto (k : ℕ → ℕ) (p ω : ℕ → ℝ)
    (hk : Tendsto k atTop atTop) (hω : Tendsto ω atTop atTop)
    (hp : ∀ i, ω (k i) / (k i : ℝ) ≤ p i) :
    Tendsto (fun i ↦ (p i / 2) * (k i : ℝ)) atTop atTop := by
  have hwk : Tendsto (fun i ↦ ω (k i) / 2) atTop atTop :=
    (hω.comp hk).atTop_div_const (by norm_num)
  apply tendsto_atTop_mono' atTop _ hwk
  filter_upwards [hk.eventually_ge_atTop 1] with i hi
  have hki : (0 : ℝ) < k i := by exact_mod_cast hi
  have hh := (div_le_iff₀ hki).mp (hp i)
  linarith

private lemma exp_neg_scaled_tendsto {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun i ↦ Real.exp (-(x i) * c)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun i ↦ x i * c) atTop atTop := hx.atTop_mul_const hc
  have hneg : Tendsto (fun i ↦ -(x i * c)) atTop atBot := tendsto_neg_atTop_atBot.comp hmul
  simpa only [neg_mul, Function.comp_def] using Real.tendsto_exp_atBot.comp hneg

end LimitBounds

open scoped Classical in
private lemma graph_probability_estimate {n k m : ℕ} (G : SimpleGraph (Fin n)) {p ε : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 16 ≤ m) (hk : 1024 * m * m ≤ k)
    (hdegree : k ≤ graphMinimumDegree G) (hε : 9 / (m : ℝ) ≤ ε)
    (hlog : Real.log (1 + 2 * (p / 2) * k) ≤
      (p / 2) * k * (1 / (2 * (m : ℝ))) ^ 2 / 512) :
    1 - 8 * Real.exp (-(p / 2) * k * (1 / (2 * (m : ℝ)))) -
      Real.exp (-(p / 2) * k * (1 / (2 * (m : ℝ))) ^ 2 / 512) ≤
      probability G.edgeFinset p
        (fun s ↦ LongCycle s ((1 - ε) * (k : ℝ))) := by
  classical
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hkpos : 0 < k := by nlinarith
  have hn := degree_forces_nonempty G hkpos hdegree
  obtain ⟨hd, hdle, hdsq, hτd⟩ := quotient_parameters hm hk
  have hdeg : ∀ x, k ≤ (neighbours G.edgeFinset x).card := by
    intro x
    rw [neighbours_edgeFinset]
    exact hdegree.trans (G.minDegree_le_degree x)
  have he := uniform_probability_bound G.edgeFinset hp hp'
    (by simpa using hn) hd hdle hdsq hdeg (by positivity) hτd hlog
  have hm' : probability G.edgeFinset p
      (fun t ↦ LongCycle t ((k - 9 * (k / m) : ℕ) : ℝ)) ≤
      probability G.edgeFinset p
      (fun t ↦ LongCycle t ((1 - ε) * (k : ℝ))) := by
    apply probability_mono G.edgeFinset hp hp'
    intro t ht h
    exact longCycle_threshold_mono (quotient_length hm hε) h
  exact he.trans hm'

open scoped Classical in
private theorem cycleProbabilitySum_tendsto_one
    (n k : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    (p ω : ℕ → ℝ) (ε : ℝ)
    (hε : 0 < ε)
    (hk : Tendsto k atTop atTop)
    (hω : Tendsto ω atTop atTop)
    (hdegree : ∀ i, k i ≤ (G i).minDegree)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_le_one : ∀ i, p i ≤ 1)
    (hp_lower : ∀ i, ω (k i) / (k i : ℝ) ≤ p i) :
    Tendsto (fun i ↦ probability (G i).edgeFinset (p i)
        (fun s ↦ LongCycle s ((1 - ε) * (k i : ℝ))))
      atTop (𝓝 1) := by
  classical
  obtain ⟨m, hm, hmε⟩ := choose_denominator hε
  let τ : ℝ := 1 / (2 * (m : ℝ))
  have hτ : 0 < τ := by
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    dsimp [τ]
    positivity
  let x := fun i ↦ (p i / 2) * (k i : ℝ)
  have hx : Tendsto x atTop atTop := half_degree_tendsto k p ω hk hω hp_lower
  have he₁ : Tendsto (fun i ↦ Real.exp (-(p i / 2) * (k i : ℝ) * τ)) atTop (𝓝 0) := by
    simpa [x] using exp_neg_scaled_tendsto hx hτ
  have he₂ : Tendsto (fun i ↦ Real.exp (-(p i / 2) * (k i : ℝ) * τ ^ 2 / 512)) atTop (𝓝 0) := by
    have h := exp_neg_scaled_tendsto hx (show 0 < τ ^ 2 / 512 by positivity)
    convert h using 1
    ext i
    congr 1
    dsimp [x]
    ring
  have hlow : Tendsto (fun i ↦ 1 - 8 * Real.exp (-(p i / 2) * (k i : ℝ) * τ) -
      Real.exp (-(p i / 2) * (k i : ℝ) * τ ^ 2 / 512)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (he₁.const_mul 8)).sub he₂
  have hlog : ∀ᶠ i in atTop, Real.log (1 + 2 * (p i / 2) * (k i : ℝ)) ≤
      (p i / 2) * (k i : ℝ) * τ ^ 2 / 512 := by
    have h := hx.eventually (log_small_eventually τ hτ)
    simpa [x, mul_assoc] using h
  have hbound : ∀ᶠ i in atTop,
      1 - 8 * Real.exp (-(p i / 2) * (k i : ℝ) * τ) -
        Real.exp (-(p i / 2) * (k i : ℝ) * τ ^ 2 / 512) ≤
        probability (G i).edgeFinset (p i)
        (fun s ↦ LongCycle s ((1 - ε) * (k i : ℝ))) := by
    filter_upwards [hk.eventually_ge_atTop (1024 * m * m), hlog] with i hki hli
    exact graph_probability_estimate (G i) (hp_nonneg i) (hp_le_one i) hm hki
      (hdegree i) hmε hli
  have hupp : ∀ᶠ i in atTop, probability (G i).edgeFinset (p i)
        (fun s ↦ LongCycle s ((1 - ε) * (k i : ℝ))) ≤ 1 := by
    apply Filter.Eventually.of_forall
    intro i
    exact probability_le_one (G i).edgeFinset (hp_nonneg i) (hp_le_one i) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hbound hupp

open scoped Classical in
private theorem binomialRandom_real_inf_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : I) (P : SimpleGraph V → Prop) :
    (binomialRandom V p).real {H | P (G ⊓ H)} =
      ∑ s ∈ G.edgeFinset.powerset,
        if P (fromEdgeSet (s : Set (Sym2 V))) then
          (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (G.edgeFinset.card - s.card)
        else 0 := by
  classical
  let good := G.edgeFinset.powerset.filter fun (s : Finset (Sym2 V)) ↦ P (fromEdgeSet (s : Set (Sym2 V)))
  let atom (s : Finset (Sym2 V)) : Set (SimpleGraph V) :=
    {H | (G ⊓ H).edgeSet = (s : Set (Sym2 V))}
  have hpart : {H | P (G ⊓ H)} = ⋃ s ∈ good, atom s := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      refine ⟨(G ⊓ H).edgeFinset, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩
      · intro e he
        exact mem_edgeFinset.mpr (edgeSet_mono inf_le_left (mem_edgeFinset.mp he))
      · simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using h
      · exact (coe_edgeFinset _).symm
    · rintro ⟨s, hs, he⟩
      change (G ⊓ H).edgeSet = ↑s at he
      simpa only [← he, fromEdgeSet_edgeSet] using (mem_filter.mp hs).2
  rw [hpart, measureReal_biUnion_finset ?_ (fun s _ ↦ measurableSet_propEvent _), ← sum_filter]
  · apply sum_congr rfl
    intro s hs
    have hsub : s ⊆ G.edgeFinset := mem_powerset.mp (mem_filter.mp hs).1
    have hdiag (e : Sym2 V) (he : e ∈ G.edgeFinset) : ¬ e.IsDiag :=
      G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)
    have hatom : atom s =
        {H | (∀ e ∈ s, e ∈ H.edgeSet) ∧ ∀ e ∈ G.edgeFinset \ s, e ∉ H.edgeSet} := by
      ext H
      change (G ⊓ H).edgeSet = ↑s ↔
        (∀ e ∈ s, e ∈ H.edgeSet) ∧ ∀ e ∈ G.edgeFinset \ s, e ∉ H.edgeSet
      rw [edgeSet_inf]
      constructor
      · intro h
        refine ⟨fun e he ↦ (show e ∈ G.edgeSet ∩ H.edgeSet by rwa [h]).2, ?_⟩
        intro e he heH
        have ⟨heG, hes⟩ := mem_sdiff.mp he
        exact hes (show e ∈ (s : Set (Sym2 V)) from h ▸ ⟨mem_edgeFinset.mp heG, heH⟩)
      · rintro ⟨hpos, hneg⟩
        ext e
        refine ⟨fun he ↦ ?_, fun he ↦ ⟨mem_edgeFinset.mp (hsub he), hpos e he⟩⟩
        by_contra hes
        exact hneg e (mem_sdiff.mpr ⟨mem_edgeFinset.mpr he.1, hes⟩) he.2
    change (binomialRandom V p).real (atom s) = _
    rw [hatom, measureReal_def, edgeProb_pattern (p := p) s (G.edgeFinset \ s)
      (fun e he ↦ hdiag e (hsub he)) (fun e he ↦ hdiag e (mem_sdiff.mp he).1)
      disjoint_sdiff_self_right, card_sdiff_of_subset hsub]
    simp
  · intro s hs t ht hst
    refine Set.disjoint_left.mpr fun H hs' ht' ↦ hst ?_
    exact Finset.coe_injective (hs'.symm.trans ht')

/-- In a sequence of finite graphs with minimum degree at least `k`, where `k → ∞`,
retain each host edge independently with probability `p ≥ ω(k) / k`, where `ω → ∞`.
For each fixed `ε > 0`, the probability of a cycle of length at least `(1 - ε) * k` tends
to one. The intersection with a binomial random graph implements retention of host edges.
This is Theorem 1.3 of Krivelevich, Lee and Sudakov, arXiv:1207.0312v3. -/
public theorem tendsto_binomialRandom_real_exists_isCycle_length_ge_of_minDegree
    {n : ℕ → ℕ} (k : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i)))
    [decAdj : ∀ i, DecidableRel (G i).Adj] (p : ℕ → I) (ω : ℕ → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hk : Tendsto k atTop atTop) (hω : Tendsto ω atTop atTop)
    (hdegree : ∀ i, k i ≤ (G i).minDegree)
    (hp : ∀ i, ω (k i) / (k i : ℝ) ≤ (p i : ℝ)) :
    Tendsto (fun i ↦ (binomialRandom (Fin (n i)) (p i)).real
      {H | ∃ v, ∃ c : (G i ⊓ H).Walk v v, c.IsCycle ∧ (1 - ε) * (k i : ℝ) ≤ (c.length : ℝ)})
      atTop (𝓝 1) := by
  have hdegreeClassical (i : ℕ) :
      k i ≤ @minDegree _ (G i) _ (fun a b ↦ Classical.propDecidable ((G i).Adj a b)) :=
    (hdegree i).trans_eq (congrArg (fun d ↦ @minDegree _ (G i) _ d) (Subsingleton.elim _ _))
  clear hdegree decAdj
  classical
  have hprob (i : ℕ) :
      (binomialRandom (Fin (n i)) (p i)).real
        {H | ∃ v, ∃ c : (G i ⊓ H).Walk v v, c.IsCycle ∧ (1 - ε) * (k i : ℝ) ≤ (c.length : ℝ)} =
      probability (G i).edgeFinset (p i : ℝ)
        (fun s ↦ LongCycle s ((1 - ε) * (k i : ℝ))) := by
    rw [binomialRandom_real_inf_eq_sum (G i) (p i)
      (fun H ↦ ∃ v, ∃ c : H.Walk v v, c.IsCycle ∧ (1 - ε) * (k i : ℝ) ≤ (c.length : ℝ))]
    rfl
  simp_rw [hprob]
  exact cycleProbabilitySum_tendsto_one n k G (fun i ↦ (p i : ℝ)) ω ε hε hk hω hdegreeClassical
    (fun i ↦ (p i).2.1) (fun i ↦ (p i).2.2) hp

end SimpleGraph
