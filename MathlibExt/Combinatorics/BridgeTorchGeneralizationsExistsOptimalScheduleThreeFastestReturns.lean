/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BridgeTorchTwo

/-! # Optimal schedules with fastest single returns

Returns are reduced to singletons by leaving unnecessary returners on the right bank.
Exchanging a returner with a faster person on that bank preserves validity and does
not increase the total cost. These transformations give an optimal capacity-three
schedule for every positive number of people.

Statements from Thang Pang Ern and Gerard Sayson, "Some Generalizations of the
Bridge and Torch Problem", *Journal of Integer Sequences* 29 (2026),
Article 26.5.6 (<https://cs.uwaterloo.ca/journals/JIS/VOL29/Ern/ern6.html>).
-/

set_option autoImplicit false

namespace MetaMathlibExt.BridgeTorchGeneralizations

@[expose] public section

open Finset

/-- **Right bank after a sequence of crossings.** Let $n$ be a natural number and let
$\tau = (A_1, \dots, A_k)$ be a finite sequence of finite sets of natural numbers. The right bank
after $\tau$ is the set of those $p \in \{1, \dots, n\}$ for which the number of indices $i$ with
$p \in A_i$ is odd.

When $\tau$ is a prefix of a schedule for the people $1, \dots, n$, these are the people who have
crossed an odd number of times, so they stand on the right bank.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Lemma 9. -/
def rightBank (n : ℕ) (τ : List (Finset ℕ)) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun p => Odd (τ.countP fun A => decide (p ∈ A))

private def singleReturns : Bool → List (Finset ℕ) → Prop
  | _, [] => True
  | true, _ :: σ => singleReturns false σ
  | false, A :: σ => A.card = 1 ∧ singleReturns true σ

private def fastestReturns (P : Finset ℕ) : Finset ℕ → Bool → List (Finset ℕ) → Prop
  | _, _, [] => True
  | L, true, A :: σ => fastestReturns P (L \ A) false σ
  | L, false, A :: σ =>
      ∃ p, A = {p} ∧ (∀ q ∈ P \ L, p ≤ q) ∧ fastestReturns P (L ∪ A) true σ

private theorem reduce_returns (P L M : Finset ℕ) (σ : List (Finset ℕ))
    (hM : M.Nonempty) (hML : M ⊆ L) (hσ : bridgeScheduleFrom 3 P L true σ = true) :
    ∃ τ, bridgeScheduleFrom 3 P M true τ = true ∧ singleReturns true τ ∧
      scheduleCost τ ≤ scheduleCost σ := by
  induction k : σ.length using Nat.strong_induction_on generalizing L M σ with
  | ind m ih =>
    cases σ with
    | nil => simp [bridgeScheduleFrom] at hσ
    | cons A σ =>
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨⟨_, hAc, hAL⟩, htail⟩ := hσ
      cases σ with
      | nil =>
        simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_false, and_true] at htail
        have hMA : M ⊆ A := by
          intro x hx
          by_contra hn
          have : x ∈ L \ A := mem_sdiff.mpr ⟨hML hx, hn⟩
          simp [htail] at this
        refine ⟨[M], ?_, trivial, ?_⟩
        · simp [bridgeScheduleFrom, hM, (card_le_card hMA).trans hAc]
        · exact sup_mono hMA
      | cons B σ =>
        simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at htail
        obtain ⟨⟨hB, _, hBR⟩, htail⟩ := htail
        have hlen : σ.length < m := by simp_all only [List.length_cons]; omega
        by_cases hD : (A ∩ M).Nonempty
        · obtain ⟨p, hp⟩ := hB
          have hsub : (M \ (A ∩ M)) ∪ {p} ⊆ (L \ A) ∪ B := by
            intro x hx
            simp only [mem_union, mem_sdiff, mem_inter, mem_singleton] at hx ⊢
            rcases hx with ⟨hm, ha⟩ | rfl
            · exact Or.inl ⟨hML hm, fun ha' => ha ⟨ha', hm⟩⟩
            · exact Or.inr hp
          obtain ⟨τ, hτ, hs, hc⟩ := ih σ.length hlen _ _ σ
            (by simp) hsub htail rfl
          refine ⟨(A ∩ M) :: {p} :: τ, ?_, by simpa [singleReturns] using hs, ?_⟩
          · have hpR : p ∈ P \ (M \ (A ∩ M)) := by
              obtain ⟨hpP, hpL⟩ := mem_sdiff.mp (hBR hp)
              apply mem_sdiff.mpr ⟨hpP, ?_⟩
              intro hm
              have hm' := mem_sdiff.mp hm
              exact hpL (mem_sdiff.mpr ⟨hML hm'.1,
                fun ha => hm'.2 (mem_inter.mpr ⟨ha, hm'.1⟩)⟩)
            simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hD, (card_le_card inter_subset_left).trans hAc, inter_subset_right⟩,
              ⟨⟨singleton_nonempty p, by simp, by simpa using hpR⟩, hτ⟩⟩
          · have hsup : (A ∩ M).sup id ≤ A.sup id := sup_mono inter_subset_left
            have hpB : p ≤ B.sup id := le_sup (f := id) hp
            simpa only [scheduleCost, List.map_cons, List.sum_cons, sup_singleton, id_eq] using
              Nat.add_le_add hsup (Nat.add_le_add hpB hc)
        · have hsub : M ⊆ (L \ A) ∪ B := by
            intro x hx
            apply mem_union_left _ (mem_sdiff.mpr ⟨hML hx, ?_⟩)
            intro ha
            exact hD ⟨x, mem_inter.mpr ⟨ha, hx⟩⟩
          obtain ⟨τ, hτ, hs, hc⟩ := ih σ.length hlen _ _ σ hM hsub htail rfl
          refine ⟨τ, hτ, hs, ?_⟩
          simp only [scheduleCost, List.map_cons, List.sum_cons] at hc ⊢
          omega

private theorem exchange_returner (P L : Finset ℕ) (side : Bool) (σ : List (Finset ℕ))
    (p q : ℕ) (hLP : L ⊆ P) (hp : p ∉ L) (hq : q ∈ L) (hpP : p ∈ P) (hpq : p ≤ q)
    (hσ : bridgeScheduleFrom 3 P L side σ = true) (hs : singleReturns side σ) :
    ∃ τ, bridgeScheduleFrom 3 P (insert p (L.erase q)) side τ = true ∧
      singleReturns side τ ∧ τ.length = σ.length ∧
      scheduleCost τ + p ≤ scheduleCost σ + q := by
  have hpne : p ≠ q := fun he => hp (he ▸ hq)
  induction σ generalizing L side with
  | nil =>
    cases side <;> simp [bridgeScheduleFrom] at hσ
    simp [hσ] at hq
  | cons A σ ih =>
    cases side with
    | false =>
      obtain ⟨hc, hs⟩ := hs
      obtain ⟨r, rfl⟩ := card_eq_one.mp hc
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨⟨_, _, hr⟩, ht⟩ := hσ
      have hrP : r ∈ P := (mem_sdiff.mp (hr (mem_singleton_self _))).1
      have hrL : r ∉ L := (mem_sdiff.mp (hr (mem_singleton_self _))).2
      by_cases hrp : r = p
      · subst r
        have hbank : insert p (L.erase q) ∪ {q} = L ∪ {p} := by
          ext x
          simp only [mem_union, mem_insert, mem_erase, mem_singleton]
          by_cases hx : x = q <;> simp_all [or_comm]
        refine ⟨{q} :: σ, ?_, ⟨by simp, hs⟩, rfl, ?_⟩
        · simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq, hbank]
          exact ⟨⟨singleton_nonempty _, by simp,
            singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hLP hq, by simp [hpne.symm]⟩)⟩, ht⟩
        · simp only [scheduleCost, List.map_cons, List.sum_cons, sup_singleton, id_eq]
          omega
      · have hrq : r ≠ q := fun he => hrL (he ▸ hq)
        have hbank : insert p (L.erase q) ∪ {r} = insert p ((L ∪ {r}).erase q) := by
          ext x
          simp only [mem_union, mem_insert, mem_erase, mem_singleton]
          by_cases hxq : x = q <;> simp_all [or_assoc, Ne.symm hrq]
        obtain ⟨τ, ht', hs', hlen, hcost⟩ := ih (L ∪ {r}) true
          (union_subset hLP (singleton_subset_iff.mpr hrP))
          (by simp [hp, Ne.symm hrp])
          (mem_union_left _ hq) ht hs
        refine ⟨{r} :: τ, ?_, ⟨by simp, hs'⟩, by simp [hlen], ?_⟩
        · simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq, hbank]
          exact ⟨⟨singleton_nonempty _, by simp,
            singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hrP, by simp [hrp, hrL]⟩)⟩, ht'⟩
        · simp only [scheduleCost, List.map_cons, List.sum_cons, sup_singleton, id_eq] at *
          omega
    | true =>
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨⟨hA, hc, hAL⟩, ht⟩ := hσ
      have hpA : p ∉ A := fun hm => hp (hAL hm)
      by_cases hqA : q ∈ A
      · have hsub : insert p (A.erase q) ⊆ insert p (L.erase q) := by
          intro x hx
          simp only [mem_insert, mem_erase] at hx ⊢
          exact hx.imp id fun h => ⟨h.1, hAL h.2⟩
        have hcard : (insert p (A.erase q)).card = A.card := by
          rw [card_insert_of_notMem (by simp [hpA]), card_erase_of_mem hqA]
          have := card_pos.mpr hA
          omega
        have hbank : insert p (L.erase q) \ insert p (A.erase q) = L \ A := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_erase]
          by_cases hxq : x = q <;> by_cases hxp : x = p <;> simp_all
        refine ⟨insert p (A.erase q) :: σ, ?_, hs, rfl, ?_⟩
        · simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq, hbank]
          exact ⟨⟨insert_nonempty _ _, hcard ▸ hc, hsub⟩, ht⟩
        · have hsup : (insert p (A.erase q)).sup id ≤ A.sup id := by
            apply Finset.sup_le
            intro x hx
            rcases mem_insert.mp hx with rfl | hx
            · exact hpq.trans (le_sup (f := id) hqA)
            · exact le_sup (f := id) (mem_of_mem_erase hx)
          simp only [scheduleCost, List.map_cons, List.sum_cons]
          omega
      · have hsub : A ⊆ insert p (L.erase q) := by
          intro x hx
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun he => hqA (he ▸ hx), hAL hx⟩)
        have hbank : insert p (L.erase q) \ A = insert p ((L \ A).erase q) := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_erase]
          by_cases hxp : x = p <;> simp_all
          tauto
        obtain ⟨τ, ht', hs', hlen, hcost⟩ := ih (L \ A) false
          (sdiff_subset.trans hLP)
          (fun hm => hp (mem_sdiff.mp hm).1) (mem_sdiff.mpr ⟨hq, hqA⟩) ht hs
        refine ⟨A :: τ, ?_, hs', by simp [hlen], ?_⟩
        · simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq, hbank]
          exact ⟨⟨hA, hc, hsub⟩, ht'⟩
        · simp only [scheduleCost, List.map_cons, List.sum_cons] at *
          omega

private theorem make_returns_fastest (P L : Finset ℕ) (σ : List (Finset ℕ))
    (hLP : L ⊆ P) (hσ : bridgeScheduleFrom 3 P L true σ = true)
    (hs : singleReturns true σ) :
    ∃ τ, bridgeScheduleFrom 3 P L true τ = true ∧ fastestReturns P L true τ ∧
      scheduleCost τ ≤ scheduleCost σ := by
  induction k : σ.length using Nat.strong_induction_on generalizing L σ with
  | ind m ih =>
    cases σ with
    | nil => simp [bridgeScheduleFrom] at hσ
    | cons A σ =>
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨hA, ht⟩ := hσ
      cases σ with
      | nil => exact ⟨[A], by simpa [bridgeScheduleFrom] using And.intro hA ht,
          trivial, le_rfl⟩
      | cons B σ =>
        obtain ⟨hc, hs⟩ := hs
        obtain ⟨q, rfl⟩ := card_eq_one.mp hc
        simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at ht
        obtain ⟨⟨_, _, hqR⟩, ht⟩ := ht
        have hq : q ∈ P \ (L \ A) := hqR (mem_singleton_self _)
        have hR : (P \ (L \ A)).Nonempty := ⟨q, hq⟩
        let p := (P \ (L \ A)).min' hR
        have hpR : p ∈ P \ (L \ A) := min'_mem _ hR
        have hpq : p ≤ q := min'_le _ q hq
        have hmin : ∀ r ∈ P \ (L \ A), p ≤ r := fun r hr => min'_le _ r hr
        obtain ⟨τ, ht', hs', hlen, hcost⟩ :
            ∃ τ, bridgeScheduleFrom 3 P ((L \ A) ∪ {p}) true τ = true ∧
              singleReturns true τ ∧ τ.length = σ.length ∧
              scheduleCost τ + p ≤ scheduleCost σ + q := by
          by_cases hpq' : p = q
          · exact ⟨σ, hpq' ▸ ht, hs, rfl, by simp [hpq']⟩
          · have hpL : p ∉ (L \ A) ∪ {q} := by
              simp [(mem_sdiff.mp hpR).2, hpq']
            have hbank : insert p (((L \ A) ∪ {q}).erase q) = (L \ A) ∪ {p} := by
              ext x
              simp only [mem_insert, mem_erase, mem_union, mem_singleton]
              have hqL := (mem_sdiff.mp hq).2
              by_cases hx : x = q <;> simp_all [or_comm]
            simpa only [hbank] using exchange_returner P ((L \ A) ∪ {q}) true σ p q
              (union_subset (sdiff_subset.trans hLP)
                (singleton_subset_iff.mpr (mem_sdiff.mp hq).1)) hpL
              (mem_union_right _ (mem_singleton_self _)) (mem_sdiff.mp hpR).1 hpq ht hs
        have hsmall : τ.length < m := by simp only [List.length_cons] at k; omega
        obtain ⟨υ, hυ, hg, hυcost⟩ := ih τ.length hsmall _ τ
          (union_subset (sdiff_subset.trans hLP)
            (singleton_subset_iff.mpr (mem_sdiff.mp hpR).1)) ht' hs' rfl
        refine ⟨A :: {p} :: υ, ?_, ⟨p, rfl, hmin, hg⟩, ?_⟩
        · simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hA, ⟨⟨singleton_nonempty _, by simp, singleton_subset_iff.mpr hpR⟩, hυ⟩⟩
        · simp only [scheduleCost, List.map_cons, List.sum_cons, sup_singleton, id_eq]
            at hcost hυcost ⊢
          omega

private theorem exists_schedule (P L : Finset ℕ) (p : ℕ) (hLP : L ⊆ P) (hp : p ∈ L) :
    ∃ σ, bridgeScheduleFrom 3 P L true σ = true := by
  induction k : L.card using Nat.strong_induction_on generalizing L with
  | ind m ih =>
    by_cases hL : L = {p}
    · subst L
      exact ⟨[{p}], by simp [bridgeScheduleFrom]⟩
    · have hother : (L.erase p).Nonempty := by
        by_contra hn
        have he : L.erase p = ∅ := not_nonempty_iff_eq_empty.mp hn
        apply hL
        simpa [he] using (insert_erase hp).symm
      obtain ⟨q, hq⟩ := hother
      obtain ⟨hqp, hqL⟩ := mem_erase.mp hq
      have hsmall : (L.erase q).card < m := by
        rw [card_erase_of_mem hqL]
        have := card_pos.mpr ⟨p, hp⟩
        omega
      obtain ⟨σ, hσ⟩ := ih (L.erase q).card hsmall (L.erase q)
        (erase_subset _ _ |>.trans hLP) (mem_erase.mpr ⟨Ne.symm hqp, hp⟩) rfl
      have hbank : (L \ {p, q}) ∪ {p} = L.erase q := by
        ext x
        simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, mem_erase]
        by_cases hxp : x = p <;> simp_all [and_comm, Ne.symm hqp]
      refine ⟨{p, q} :: {p} :: σ, ?_⟩
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq, hbank]
      exact ⟨⟨by simp, by simp [Ne.symm hqp], by simp [insert_subset_iff, hp, hqL]⟩,
        ⟨⟨by simp, by simp, by simp [singleton_subset_iff, hLP hp]⟩, hσ⟩⟩

private theorem crossing_counts (P L A : Finset ℕ) (side : Bool) (τ : List (Finset ℕ))
    (hA : A ⊆ if side then L else P \ L)
    (hτ : ∀ q ∈ P, Odd (τ.countP fun B => decide (q ∈ B)) ↔ q ∉ L) :
    ∀ q ∈ P, Odd ((τ ++ [A]).countP fun B => decide (q ∈ B)) ↔
      q ∉ if side then L \ A else L ∪ A := by
  intro q hq
  have h := hτ q hq
  rw [Nat.odd_iff] at h ⊢
  simp only [List.countP_append, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_union, mem_sdiff] at *
  · by_cases ha : q ∈ A
    · have hn := (mem_sdiff.mp (hA ha)).2
      have hmod := h.mpr hn
      simp only [ha, ↓reduceIte, or_true, not_true_eq_false]
      simp only [iff_false]
      omega
    · simp [ha, h]
  · by_cases ha : q ∈ A
    · have hl := hA ha
      have hmod : (τ.countP fun B => decide (q ∈ B)) % 2 ≠ 1 := fun hm => h.mp hm hl
      simp only [ha, hl, ↓reduceIte, not_true_eq_false, and_false, not_false_eq_true]
      simp only [iff_true]
      omega
    · simp [ha, h]

private theorem fastest_returns_index (n : ℕ) (L : Finset ℕ) (side : Bool)
    (σ τ : List (Finset ℕ)) (hσ : bridgeScheduleFrom 3 (Icc 1 n) L side σ = true)
    (hg : fastestReturns (Icc 1 n) L side σ)
    (hτ : ∀ q ∈ Icc 1 n, Odd (τ.countP fun B => decide (q ∈ B)) ↔ q ∉ L) :
    ∀ (i : ℕ) (hi : i < σ.length), i % 2 = (if side then 1 else 0) →
      ∃ p, σ[i] = {p} ∧ ∀ q ∈ rightBank n (τ ++ σ.take i), p ≤ q := by
  induction σ generalizing L side τ with
  | nil => simp
  | cons A σ ih =>
    cases side with
    | false =>
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨hA, ht⟩ := hσ
      obtain ⟨p, rfl, hmin, hg⟩ := hg
      intro i hi hodd
      cases i with
      | zero =>
        refine ⟨p, rfl, ?_⟩
        intro q hq
        simp only [List.take_zero, List.append_nil, rightBank, mem_filter] at hq
        exact hmin q (mem_sdiff.mpr ⟨hq.1, (hτ q hq.1).mp hq.2⟩)
      | succ i =>
        have hcounts := crossing_counts (Icc 1 n) L {p} false τ hA.2.2 hτ
        have hi' : i < σ.length := by simpa using hi
        have hodd' : i % 2 = 1 := by simp only [Bool.false_eq_true, ↓reduceIte] at hodd; omega
        have heq : (τ ++ [{p}]) ++ σ.take i = τ ++ ({p} :: σ.take i) := by
          rw [List.append_assoc]
          rfl
        obtain ⟨r, hr, hright⟩ := ih (L ∪ {p}) true (τ ++ [{p}]) ht hg hcounts i hi' hodd'
        refine ⟨r, hr, ?_⟩
        rw [List.take_succ_cons, ← heq]
        exact hright
    | true =>
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨hA, ht⟩ := hσ
      intro i hi hodd
      cases i with
      | zero => simp at hodd
      | succ i =>
        have hcounts := crossing_counts (Icc 1 n) L A true τ hA.2.2 hτ
        have hi' : i < σ.length := by simpa using hi
        have hodd' : i % 2 = 0 := by simp only [↓reduceIte] at hodd; omega
        simpa only [List.take_succ_cons, List.append_assoc, List.singleton_append,
          List.getElem_cons_succ] using
          ih (L \ A) false (τ ++ [A]) ht hg hcounts i hi' hodd'

/-- **Optimal capacity-3 schedules with fastest single returns.** Let $n \ge 1$ and consider the
people $1, \dots, n$, person $i$ having crossing time $i$, on a bridge of capacity $3$ with one
torch. Then some schedule has total time equal to the optimal crossing time $T_3(n)$ and the
following property: every return (a crossing at an odd position, counting from $0$) carries a
single person $p$, and $p \le q$ for every person $q$ on the right bank just before that return.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Lemma 9 (`jis-2026-26.5.6-lem-9`). -/
public theorem exists_optimal_schedule_three_fastest_returns (n : ℕ) (hn : 1 ≤ n) :
    ∃ σ, IsBridgeSchedule 3 n σ ∧ scheduleCost σ = bridgeTime 3 n ∧
      ∀ (i : ℕ) (hi : i < σ.length), Odd i →
        ∃ p, σ[i] = {p} ∧ ∀ q ∈ rightBank n (σ.take i), p ≤ q := by
  have h1 : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn⟩
  obtain ⟨σ, hσ⟩ := exists_schedule (Icc 1 n) (Icc 1 n) 1 Subset.rfl h1
  obtain ⟨σ, hσ, hcost⟩ := Nat.sInf_mem
    (s := {t | ∃ σ, IsBridgeSchedule 3 n σ ∧ scheduleCost σ = t}) ⟨_, σ, hσ, rfl⟩
  change scheduleCost σ = bridgeTime 3 n at hcost
  obtain ⟨τ, hτ, hs, hτcost⟩ := reduce_returns (Icc 1 n) (Icc 1 n) (Icc 1 n) σ
    ⟨1, h1⟩ Subset.rfl hσ
  obtain ⟨υ, hυ, hg, hυcost⟩ := make_returns_fastest (Icc 1 n) (Icc 1 n) τ
    Subset.rfl hτ hs
  refine ⟨υ, hυ, le_antisymm (hcost ▸ hυcost.trans hτcost)
    (bridgeTime_le_scheduleCost hυ), ?_⟩
  intro i hi hodd
  simpa only [List.nil_append] using fastest_returns_index n (Icc 1 n) true υ [] hυ hg
    (by intro q hq; simp [hq]) i hi (Nat.odd_iff.mp hodd)

end

end MetaMathlibExt.BridgeTorchGeneralizations
