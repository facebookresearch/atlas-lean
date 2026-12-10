/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortLocality

/-! # Closest Short Branch -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

open Equiv Equiv.Perm Finset

variable {n : ℕ}

@[simp] lemma act_append (ms qs : List (ShortLocalMove n)) :
    act (ms ++ qs) = act ms * act qs := by simp [act, List.prod_append]

/- The positions where two permutation words differ. -/
def disagreement (x y : Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ y i

@[simp] lemma mem_disagreement {x y : Perm (Fin n)} {i : Fin n} :
    i ∈ disagreement x y ↔ x i ≠ y i := by simp [disagreement]

lemma disagreement_subset_touched {x y : Perm (Fin n)} {ms : List (ShortLocalMove n)}
    (h : x * act ms = y) : disagreement x y ⊆ touched ms := by
  intro i hi
  by_contra hnot
  apply mem_disagreement.mp hi
  rw [← h, mul_apply, act_fixes_if_not_touched ms hnot]

/- If a permutation fixes the complement of `s`, it sends every point of `s` into `s`. -/
private lemma perm_mem_of_fixes_outside (p : Perm (Fin n)) (s : Finset (Fin n))
    (h : ∀ i ∉ s, p i = i) {i : Fin n} (hi : i ∈ s) : p i ∈ s := by
  by_contra hp
  have he : p i = i := p.injective (h (p i) hp)
  exact hp (he.symm ▸ hi)

/- A trace taking `c` to `y` can be restricted to the disagreement components of `x` and `y`
if `x` and `c` agree near every position where `x` and `y` differ. -/
lemma repair_with_retain {x c y : Perm (Fin n)} {ms : List (ShortLocalMove n)}
    (hcy : c * act ms = y)
    (hnear : ∀ i, (∃ j ∈ disagreement x y, Close (3 * ms.length) i j) → x i = c i) :
    x * act (retain ms (disagreement x y)) = y := by
  let s := disagreement x y
  let u := selected (touched ms) s
  obtain ⟨hin, hout⟩ := act_retain ms s
  have hsub : s ⊆ u := by
    intro i hi
    apply mem_selected_of_mem _ hi
    apply disagreement_subset_touched hcy
    apply mem_disagreement.mpr
    have he := hnear i ⟨i, hi, by unfold Close; omega⟩
    exact fun hc => mem_disagreement.mp hi (he.trans hc)
  apply Equiv.ext
  intro i
  change x (act (retain ms s) i) = y i
  by_cases hi : i ∈ u
  · have hj := perm_mem_of_fixes_outside (act (retain ms s)) u hout hi
    calc
      x (act (retain ms s) i) = c (act (retain ms s) i) := hnear _ (selected_close ms s hj)
      _ = c (act ms i) := congrArg c (hin i hi)
      _ = y i := DFunLike.congr_fun hcy i
  · rw [hout i hi]
    by_contra he
    exact hi (hsub (mem_disagreement.mpr he))

/- At most `d` positional moves satisfying a specified legal move predicate. The support
certificate alone does not make a move legal. -/
def Within (legal : ShortLocalMove n → Prop) (x y : Perm (Fin n)) (d : ℕ) : Prop :=
  ∃ ms : List (ShortLocalMove n), ms.length ≤ d ∧ x * act ms = y ∧ ∀ m ∈ ms, legal m

variable {legal : ShortLocalMove n → Prop}

lemma card_disagreement_le {x y : Perm (Fin n)} {d : ℕ} (h : Within legal x y d) :
    (disagreement x y).card ≤ 3 * d := by
  obtain ⟨ms, hlen, hact, _⟩ := h
  exact (card_le_card (disagreement_subset_touched hact)).trans
    ((card_touched_le ms).trans (Nat.mul_le_mul_left 3 hlen))

lemma within_add {x c y : Perm (Fin n)} {r d : ℕ} (hxc : Within legal x c r)
    (hcy : Within legal c y d) : Within legal x y (r + d) := by
  obtain ⟨ms, hm, he, hlm⟩ := hxc
  obtain ⟨qs, hq, hf, hlq⟩ := hcy
  refine ⟨ms ++ qs, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [act_append, ← mul_assoc, he, hf]
  · intro a ha
    exact (List.mem_append.mp ha).elim (hlm a) (hlq a)

/- A radius witness can be chosen to use only legal moves in the fixed `3*d` neighborhood. -/
lemma within_iff_local {x y : Perm (Fin n)} {d : ℕ} :
    Within legal x y d ↔ ∃ ms : List (ShortLocalMove n), ms.length ≤ d ∧ x * act ms = y ∧
      (∀ m ∈ ms, legal m) ∧
      ∀ m ∈ ms, ∀ i ∈ m.span, ∃ j ∈ disagreement x y, Close (3 * d) i j := by
  constructor
  · rintro ⟨ms, hlen, hact, hlegal⟩
    refine ⟨retain ms (disagreement x y), (retain_length_le ..).trans hlen,
      repair_with_retain hact (fun _ _ => rfl), fun m hm => hlegal m (mem_retain.mp hm).1, ?_⟩
    intro m hm i hi
    obtain ⟨j, hj, hclose⟩ := retained_span_close hm hi
    exact ⟨j, hj, close_weaken hclose (Nat.mul_le_mul_left 3 hlen)⟩
  · rintro ⟨ms, hlen, hact, hlegal, _⟩
    exact ⟨ms, hlen, hact, hlegal⟩

lemma violation_has_near_disagreement {x c y : Perm (Fin n)} {d : ℕ}
    (hxy : ¬ Within legal x y d) (hcy : Within legal c y d) :
    ∃ i, x i ≠ c i ∧ ∃ j ∈ disagreement x y, Close (3 * d) i j := by
  by_contra h
  obtain ⟨ms, hlen, hact, hlegal⟩ := hcy
  apply hxy
  refine ⟨retain ms (disagreement x y), (retain_length_le ..).trans hlen,
    repair_with_retain hact ?_, fun m hm => hlegal m (mem_retain.mp hm).1⟩
  rintro i ⟨j, hj, hclose⟩
  by_contra hne
  exact h ⟨i, hne, j, hj, close_weaken hclose (Nat.mul_le_mul_left 3 hlen)⟩

private lemma commute_of_disjoint_spans (p q : ShortLocalMove n)
    (h : ∀ i ∈ p.span, i ∉ q.span) : p.perm * q.perm = q.perm * p.perm := by
  ext i
  simp only [mul_apply]
  by_cases hp : i ∈ p.span
  · rw [q.fixes i (h i hp), q.fixes _ (h _ (perm_mem_of_fixes_outside p.perm p.span p.fixes hp))]
  · by_cases hq : i ∈ q.span
    · have hqp := perm_mem_of_fixes_outside q.perm q.span q.fixes hq
      rw [p.fixes i hp, p.fixes _ (fun hi => h _ hi hqp)]
    · rw [p.fixes i hp, q.fixes i hq, p.fixes i hp]

private lemma act_commute_of_disjoint_spans (p : ShortLocalMove n) (ms : List (ShortLocalMove n))
    (h : ∀ q ∈ ms, ∀ i ∈ q.span, i ∉ p.span) : act ms * p.perm = p.perm * act ms := by
  induction ms with
  | nil => simp
  | cons q ms ih =>
    have hcomm := commute_of_disjoint_spans q p (h q List.mem_cons_self)
    have htail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    calc
      act (q :: ms) * p.perm = q.perm * (act ms * p.perm) := by rw [act_cons, mul_assoc]
      _ = (q.perm * p.perm) * act ms := by rw [htail, mul_assoc]
      _ = p.perm * act (q :: ms) := by rw [hcomm, mul_assoc, act_cons]

private lemma exists_first_where {α : Type*} (P : α → Prop) [DecidablePred P] (ms : List α)
    (h : ∃ m ∈ ms, P m) : ∃ pre m post, ms = pre ++ m :: post ∧ P m ∧ ∀ a ∈ pre, ¬ P a := by
  induction ms with
  | nil => simp at h
  | cons a ms ih =>
    by_cases ha : P a
    · exact ⟨[], a, ms, rfl, ha, by simp⟩
    · have ht : ∃ m ∈ ms, P m := by
        obtain ⟨m, hm, hp⟩ := h
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (ha hp).elim
        · exact ⟨m, hm, hp⟩
      obtain ⟨pre, m, post, he, hp, hpre⟩ := ih ht
      refine ⟨a :: pre, m, post, by simp only [List.cons_append, he], hp, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hpre b hb

private lemma perm_move_to_front {α : Type*} (m : α) (pre post : List α) :
    (m :: (pre ++ post)).Perm (pre ++ m :: post) := by
  induction pre with
  | nil => exact .refl _
  | cons a pre ih =>
    simp only [List.cons_append]
    exact (List.Perm.swap _ _ _).trans (.cons a ih)

/- A prescribed touched component can supply the first move, without changing the trace action.
The output is a reordering of the input trace, so no extra move or additional move type is used. -/
lemma exists_local_first_move (ms : List (ShortLocalMove n)) {i : Fin n}
    (hi : i ∈ touched ms) : ∃ m post, (m :: post).Perm ms ∧ act (m :: post) = act ms ∧
      ∀ j ∈ m.span, Close (3 * ms.length) j i := by
  let P := fun m : ShortLocalMove n => Connected (touched ms) m.lo i
  have hdec : DecidablePred P := fun _ => inferInstanceAs (Decidable (Connected _ _ _))
  obtain ⟨q, hq, hiq⟩ := mem_touched.mp hi
  have hex : ∃ m ∈ ms, P m := ⟨q, hq, connected_of_mem_span hq q.lo_mem_span hiq⟩
  obtain ⟨pre, m, post, he, hm, hpre⟩ := @exists_first_where _ P hdec ms hex
  have hm' : m ∈ ms := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  have hmcon : Connected (touched ms) m.lo i := hm
  have hcomm : act pre * m.perm = m.perm * act pre := by
    apply act_commute_of_disjoint_spans
    intro a ha j hja hjm
    have ha' : a ∈ ms := by rw [he]; exact List.mem_append_left _ ha
    apply hpre a ha
    exact connected_trans (connected_of_mem_span ha' a.lo_mem_span hja)
      (connected_trans (connected_of_mem_span hm' hjm m.lo_mem_span) hmcon)
  refine ⟨m, pre ++ post, ?_, ?_, ?_⟩
  · rw [he]
    exact perm_move_to_front m pre post
  · rw [he, act_append, act_cons, act_cons, act_append, ← mul_assoc, ← hcomm, mul_assoc]
  · intro j hj
    exact close_weaken (connected_close
      (connected_trans (connected_of_mem_span hm' hj m.lo_mem_span) hmcon)) (card_touched_le ms)

/- An unsatisfied row provides a bounded neighborhood containing a first move on a trace
from `x` to any feasible `c` reachable within `r` moves. -/
lemma exists_branch_step {x c y : Perm (Fin n)} {d r : ℕ}
    (hxy : ¬ Within legal x y d) (hcy : Within legal c y d) (hxc : Within legal x c r) :
    ∃ m : ShortLocalMove n, legal m ∧
      (∀ i ∈ m.span, ∃ j ∈ disagreement x y, Close (3 * (d + r)) i j) ∧
        Within legal (x * m.perm) c (r - 1) := by
  obtain ⟨i, hne, j, hj, hij⟩ := violation_has_near_disagreement hxy hcy
  obtain ⟨ms, hlen, hact, hlegal⟩ := hxc
  have hi := disagreement_subset_touched hact (mem_disagreement.mpr hne)
  obtain ⟨m, post, hp, ha, hclose⟩ := exists_local_first_move ms hi
  refine ⟨m, hlegal m (hp.mem_iff.mp List.mem_cons_self), ?_, ⟨post, ?_, ?_, ?_⟩⟩
  · intro a hmem
    refine ⟨j, hj, close_weaken (close_trans (hclose a hmem) hij) ?_⟩
    omega
  · have hpl := hp.length_eq
    simp only [List.length_cons] at hpl
    omega
  · calc
      (x * m.perm) * act post = x * act (m :: post) := by rw [act_cons, mul_assoc]
      _ = c := by rw [ha, hact]
  · exact fun a ham => hlegal a (hp.mem_iff.mp (List.mem_cons_of_mem _ ham))

end Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
