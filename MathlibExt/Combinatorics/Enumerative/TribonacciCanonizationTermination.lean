/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.GetD
public import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciLeftmostCarryBoundaryWeight

/-!
# Termination of Tribonacci digit canonization

Use the sum of digits weighted by their distance from the right end as a decreasing natural
number. To show that an update never runs out of digits, reserve a suffix of fixed length:
inside the suffix, three times the mass of each tail is at most its length. The first digit
of the reserved suffix and all digits to its left are proper. This bound survives the shifts
of one or two units of mass to the right in a boundary update.

See [Chen et al., Theorem 16,
pp. 22–23](https://cs.uwaterloo.ca/journals/JIS/VOL28/Khovanova/khova43.pdf#page=22).
-/

namespace MetaMathlibExt.TribonacciTermination

private abbrev bad (w : List ℕ) := ∃ d ∈ w, 2 ≤ d
private abbrev canonical (w : List ℕ) := (∀ d ∈ w, d ≤ 1) ∧ ¬ [1, 1, 1] <:+: w
private abbrev boundary (w : List ℕ) := w.findIdx (fun d => 2 ≤ d)

private def moment : List ℕ → ℕ
  | [] => 0
  | d :: t => d * (t.length + 1) + moment t

private def Room (L : ℕ) : List ℕ → Prop
  | [] => True
  | d :: t => (t.length + 1 ≤ L → 3 * (d + t.sum) ≤ t.length + 1) ∧
      (L ≤ t.length + 1 → d ≤ 1) ∧ Room L t

private lemma room_tail {L a t} (h : Room L (a :: t)) : Room L t := h.2.2
private lemma room_drop_prefix {L} (p t : List ℕ) (h : Room L (p ++ t)) : Room L t := by
  induction p with
  | nil => exact h
  | cons a p ih => exact ih (room_tail h)

private lemma room_leading_zero {L w} (h : Room L w) : Room L (0 :: w) := by
  refine ⟨?_, by simp, h⟩; cases w with
  | nil => simp
  | cons a t => intro hl; have := h.1 (by simp only [List.length_cons] at hl; omega)
                simp only [List.length_cons, List.sum_cons]; omega

private lemma room_replace {L} (p v u : List ℕ) (h : Room L (p ++ v)) (hr : Room L u)
    (hlen : u.length = v.length) (hs : u.sum ≤ v.sum) : Room L (p ++ u) := by
  induction p with
  | nil => exact hr
  | cons d p ih =>
    change Room L (d :: (p ++ v)) at h
    change Room L (d :: (p ++ u))
    have hc := h.1; have hd := h.2.1
    refine ⟨?_, ?_, ih (room_tail h)⟩ <;>
      simp only [List.length_append, List.sum_append, hlen] at * <;> omega

private lemma moment_replace (p v u : List ℕ) (hl : u.length = v.length)
    (hm : moment u < moment v) :
    moment (p ++ u) < moment (p ++ v) := by
  induction p with
  | nil => exact hm
  | cons d p ih =>
    simp only [List.cons_append, moment, List.length_append, hl, Nat.add_lt_add_iff_left, ih]

-- Find the proper digit just before the first improper one; the virtual leading zero
-- supplies it even if the first actual digit is improper.
private lemma split_bad (w : List ℕ) (hw : bad w) (d : ℕ) (hd : d ≤ 1) :
    ∃ p a b t, d :: w = p ++ a :: b :: t ∧ boundary (d :: w) = p.length + 1 ∧
      (∀ e ∈ p, e ≤ 1) ∧ a ≤ 1 ∧ 2 ≤ b := by
  induction w generalizing d with
  | nil => simp [bad] at hw
  | cons x w ih =>
    have hdf : ¬2 ≤ d := by omega
    by_cases hx : 2 ≤ x
    · exact ⟨[], d, x, w, rfl, by simp [boundary, List.findIdx_cons, hdf, hx], by simp, hd, hx⟩
    · obtain ⟨p, a, b, t, he, hi, hp, ha, hb⟩ := ih (by
        obtain ⟨b, hb, hh⟩ := hw
        exact ⟨b, (List.mem_cons.mp hb).resolve_left (fun e => hx (e ▸ hh)), hh⟩) x (by omega)
      exact ⟨d :: p, a, b, t, congrArg (d :: ·) he,
        by simp [boundary, List.findIdx_cons, hdf] at hi ⊢; omega,
        by simpa using And.intro hd hp, ha, hb⟩

private lemma room_zeros (k L : ℕ) : Room L (List.replicate k 0) := by
  induction k with
  | zero => trivial
  | succ k ih => rw [List.replicate_succ]; exact room_leading_zero ih

private lemma room_padding (t : List ℕ) (k L : ℕ) (hs : 3 * t.sum ≤ k) (hl : t.length + k < L) :
    Room L (t ++ List.replicate k 0) := by
  induction t with
  | nil => exact room_zeros k L
  | cons d t ih =>
    change Room L (d :: (t ++ List.replicate k 0))
    simp only [List.sum_cons, List.length_cons] at hs hl
    refine ⟨?_, ?_, ih (by omega) (by omega)⟩ <;>
      simp only [List.length_append, List.sum_append, List.length_replicate, List.sum_replicate,
        nsmul_zero, Nat.add_zero] <;> omega

private lemma room_prefix {L} (p u : List ℕ) (hp : ∀ d ∈ p, d ≤ 1) (hl : L ≤ u.length)
    (h : Room L u) : Room L (p ++ u) := by
  induction p with
  | nil => exact h
  | cons d p ih =>
    change Room L (d :: (p ++ u))
    refine ⟨?_, fun _ => hp _ (by simp), ih (fun e he => hp _ (by simp [he]))⟩
    simp only [List.length_append]; omega

private lemma initial_room (w : List ℕ) (hw : bad w) (k : ℕ)
    (hk : 3 * tribonacciImproperWeight w ≤ k) :
    ∃ L, Room L (w ++ List.replicate k 0) := by
  obtain ⟨p, a, b, t, he, hi, hp, ha, hb⟩ := split_bad w hw 0 (by decide)
  have hmass : a + b + t.sum ≤ tribonacciImproperWeight w := by
    unfold tribonacciImproperWeight
    change _ ≤ (((0 :: w).take (boundary (0 :: w))).reverse.takeWhile _).sum +
      ((0 :: w).drop (boundary (0 :: w))).sum
    rw [hi, he]
    have split : p ++ a :: b :: t = (p ++ [a]) ++ b :: t := by simp
    rw [split]; simp only [show p.length + 1 = (p ++ [a]).length by simp,
      List.take_left, List.drop_left, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.sum_cons]
    by_cases hz : a = 0 <;> simp [hz]; omega
  let L := (b :: t).length + k + 1
  have hr : Room L ((a :: b :: t) ++ List.replicate k 0) := by
    refine ⟨?_, fun _ => ha,
      room_padding _ _ _ (by simp only [List.sum_cons]; omega) (by dsimp [L]; omega)⟩
    simp [L]; omega
  have len : L ≤ ((a :: b :: t) ++ List.replicate k 0).length := by simp [L]; omega
  have all := room_prefix p _ hp len hr
  rw [← List.append_assoc, ← he] at all
  exact ⟨L, room_tail all⟩

-- Every leftmost carry is preceded by zero unless it is at the very start: if
-- all four digits were positive the preceding triple would have been chosen instead.
private lemma carry_shape (d : ℕ) (w u : List ℕ) (hu : tribonacciLeftmostCarry (d :: w) = some u) :
    ∃ p z a b c t, d :: w = p ++ z :: (a + 1) :: (b + 1) :: (c + 1) :: t ∧
      u = p ++ (z + 1) :: a :: b :: c :: t ∧ (z = 0 ∨ p = []) := by
  induction w generalizing d u with
  | nil => contradiction
  | cons x xs ih =>
    rcases xs with _ | ⟨y, _ | ⟨v, t⟩⟩
    · contradiction
    · contradiction
    · rw [tribonacciLeftmostCarry] at hu; split at hu
      · rename_i hp; obtain ⟨hx, hy, hv⟩ := hp
        obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
        obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
        exact ⟨[], d, a, b, c, t, rfl, (Option.some.inj hu).symm, .inr rfl⟩
      · rename_i hn
        cases hstep : tribonacciLeftmostCarry (x :: y :: v :: t) with
        | none => simp [hstep] at hu
        | some l =>
          rw [hstep] at hu; obtain rfl := (Option.some.inj hu).symm
          obtain ⟨p, z, a, b, c, rest, hs, hr, hz⟩ := ih x l hstep
          have z0 : z = 0 := by
            rcases hz with e | rfl
            · exact e
            · simp only [List.nil_append, List.cons.injEq] at hs; omega
          exact ⟨d :: p, z, a, b, c, rest, congrArg (d :: ·) hs, congrArg (d :: ·) hr, .inl z0⟩

private lemma triple_has_carry (d : ℕ) (p t : List ℕ) :
    tribonacciLeftmostCarry (d :: (p ++ [1, 1, 1] ++ t)) ≠ none := by
  induction p generalizing d with
  | nil => simp [tribonacciLeftmostCarry]
  | cons x p ih =>
    have hn := ih x
    change tribonacciLeftmostCarry (d :: x :: (p ++ [1, 1, 1] ++ t)) ≠ none
    generalize he : p ++ [1, 1, 1] ++ t = u at *
    have hl := congrArg List.length he; simp only [List.length_append, List.length_cons,
      List.length_nil] at hl
    change tribonacciLeftmostCarry (d :: x :: u) ≠ none
    rcases u with _ | ⟨a, _ | ⟨b, w⟩⟩ <;>
      try (simp only [List.length_nil, List.length_cons] at hl; omega)
    rw [tribonacciLeftmostCarry]; split <;> simp_all

private lemma carry_room {L a b c t} (h : Room L (0 :: (a + 1) :: (b + 1) :: (c + 1) :: t)) :
    Room L (1 :: a :: b :: c :: t) := by
  have ht := room_drop_prefix [0, a + 1, b + 1, c + 1] t h
  simp only [Room, List.length_cons, List.sum_cons] at h ⊢
  repeat' apply And.intro
  all_goals first | exact ht | omega

-- Moving mass at most three places right costs one unit of the old suffix mass.
-- The old improper digit lies strictly inside the reserved suffix.
private lemma a_room {L a b c d t} (h : Room L (0 :: (a + 2) :: b :: c :: d :: t)) :
    Room L (1 :: a :: b :: c :: (d + 1) :: t) := by
  have ht := room_drop_prefix [0, a + 2, b, c, d] t h
  simp only [Room, List.length_cons, List.sum_cons] at h ⊢
  repeat' apply And.intro
  all_goals first | exact ht | omega

-- For the two increments in this update, use the tail at the preceding one for
-- the nearer increment, and the tail at the improper digit for the farther one.
private lemma b_room {L z a b c d t} (h : Room L (z :: 1 :: (a + 2) :: b :: c :: d :: t)) :
    Room L (1 :: 0 :: a :: b :: (c + 1) :: (d + 1) :: t) := by
  have ht := room_drop_prefix [z, 1, a + 2, b, c, d] t h
  simp only [Room, List.length_cons, List.sum_cons] at h ⊢
  repeat' apply And.intro
  all_goals first | exact ht | omega

private abbrev progress (L : ℕ) (w u : List ℕ) := Room L u ∧ moment u < moment w

private lemma carry_progress {L w u} (h : Room L (0 :: w))
    (hu : tribonacciLeftmostCarry (0 :: w) = some u) :
    progress L w u := by
  obtain ⟨p, z, a, b, c, t, he, rfl, hz⟩ := carry_shape 0 w u hu
  have hzero : z = 0 := hz.elim id (by rintro rfl; exact (List.cons.inj he).1.symm)
  subst z
  have m : moment (0 :: w) = moment w := by simp [moment]
  rw [he] at h m
  refine ⟨room_replace p _ _ h (carry_room (room_drop_prefix p _ h)) (by simp) (by simp; omega), ?_⟩
  rw [← m]; apply moment_replace p _ _ (by simp)
  simp only [moment, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_add]; omega

private lemma a_progress {L a b c d : ℕ} {p t : List ℕ}
    (h : Room L (p ++ 0 :: (a + 2) :: b :: c :: d :: t)) :
    progress L (p ++ 0 :: (a + 2) :: b :: c :: d :: t) (p ++ 1 :: a :: b :: c :: (d + 1) :: t) := by
  refine ⟨room_replace p _ _ h (a_room (room_drop_prefix p _ h)) (by simp) (by simp; omega), ?_⟩
  apply moment_replace p _ _ (by simp)
  simp only [moment, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_add]; omega

private lemma b_progress {L z a b c d : ℕ} {p t : List ℕ}
    (h : Room L (p ++ z :: 1 :: (a + 2) :: b :: c :: d :: t)) :
    progress L (p ++ z :: 1 :: (a + 2) :: b :: c :: d :: t)
      (p ++ 1 :: 0 :: a :: b :: (c + 1) :: (d + 1) :: t) := by
  refine ⟨room_replace p _ _ h (b_room (room_drop_prefix p _ h)) (by simp) (by simp; omega), ?_⟩
  apply moment_replace p _ _ (by simp)
  simp only [moment, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_add]; omega

private lemma step_a {w p t : List ℕ} {a b c d : ℕ}
    (hn : tribonacciLeftmostCarry (0 :: w) = none)
    (hp : boundary (0 :: w) = p.length + 1) (he : 0 :: w = p ++ 0 :: (a + 2) :: b :: c :: d :: t) :
    tribonacciCanonizationStep w = some (p ++ 1 :: a :: b :: c :: (d + 1) :: t) := by
  unfold boundary at hp
  unfold tribonacciCanonizationStep; simp only [hn, hp]; rw [he]
  simp (disch := omega) only [List.length_append, List.length_cons, ite_eq_left,
    List.getD_append_right, List.set_append_right, Nat.add_assoc, Nat.reduceAdd,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left,
    Nat.sub_self, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero,
    List.set_cons_succ, ite_true]

private lemma step_b {w p t : List ℕ} {z a b c d : ℕ}
    (hn : tribonacciLeftmostCarry (0 :: w) = none)
    (hp : boundary (0 :: w) = p.length + 2)
    (he : 0 :: w = p ++ z :: 1 :: (a + 2) :: b :: c :: d :: t) :
    tribonacciCanonizationStep w = some (p ++ 1 :: 0 :: a :: b :: (c + 1) :: (d + 1) :: t) := by
  unfold boundary at hp
  unfold tribonacciCanonizationStep; simp only [hn, hp]; rw [he]
  have idx : p.length + 2 - 1 = p.length + 1 := by omega
  simp (disch := omega) only [idx, List.length_append, List.length_cons, ite_eq_left, ite_eq_right,
    List.getD_append_right, List.set_append_right, Nat.add_assoc, Nat.reduceAdd,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left,
    Nat.sub_self, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]

private lemma next {L w} (hr : Room L w) (hn : ¬ canonical w) :
    ∃ u, tribonacciCanonizationStep w = some u ∧ progress L w u := by
  have room := room_leading_zero hr
  cases hcarry : tribonacciLeftmostCarry (0 :: w) with
  | some u => exact ⟨u, by simp [tribonacciCanonizationStep, hcarry], carry_progress room hcarry⟩
  | none =>
    have hw : bad w := by
      by_contra no
      apply hn
      refine ⟨fun d hd => by by_contra! h; exact no ⟨d, hd, h⟩, ?_⟩
      rintro ⟨p, t, e⟩
      exact triple_has_carry 0 p t (e ▸ hcarry)
    obtain ⟨p, y, a, t, he, hp, hpre, hy, ha⟩ := split_bad w hw 0 (by decide)
    rw [he] at room
    have hboundary := room_tail (room_drop_prefix p _ room)
    have short : t.length + 1 ≤ L := by have := hboundary.2.1; omega
    have len : 3 ≤ t.length := by have := hboundary.1 short; omega
    rcases t with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩ <;> simp at len
    obtain ⟨A, rfl⟩ : ∃ A, a = A + 2 := ⟨a - 2, by omega⟩
    have m : moment (0 :: w) = moment w := by simp [moment]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with rfl | rfl
    · refine ⟨_, step_a hcarry hp he, ?_⟩
      have h := a_progress room; exact ⟨h.1, h.2.trans_eq ((congrArg moment he).symm.trans m)⟩
    · obtain ⟨s, z, rfl⟩ : ∃ s z, p = s ++ [z] := by
        cases p using List.reverseRecOn with
        | nil => simp at he
        | append_singleton s z => exact ⟨s, z, rfl⟩
      simp only [List.append_assoc, List.singleton_append] at he room
      simp only [List.length_append, List.length_cons, List.length_nil] at hp
      refine ⟨_, step_b hcarry hp he, ?_⟩
      have h := b_progress room; exact ⟨h.1, h.2.trans_eq ((congrArg moment he).symm.trans m)⟩

private lemma finish (L : ℕ) (w : List ℕ) (hw : Room L w) :
    ∃ n v, tribonacciCanonizationRun n w = some v ∧ canonical v := by
  generalize hk : moment w = k
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    by_cases hc : canonical w
    · exact ⟨0, w, rfl, hc⟩
    · obtain ⟨u, hs, hu, hm⟩ := next hw hc
      obtain ⟨n, v, hn, hv⟩ := ih (moment u) (hm.trans_eq hk) u hu rfl
      refine ⟨n + 1, v, ?_, hv⟩
      simpa only [tribonacciCanonizationRun, ite_eq_right hc, hs, Option.bind_some] using hn

end MetaMathlibExt.TribonacciTermination

namespace MetaMathlibExt

open TribonacciTermination in
/-- **Termination of the canonization procedure.** Words are written most significant digit
first. Let $w$ be a word of natural numbers with some digit at least $2$, let $m$ be its
improper weight, and let $k \ge 3m$. Then there is an $n$ such that running at most $n$ steps
of the canonization procedure on $w 0^k$ ($w$ followed by $k$ zeros) yields a word whose
digits are all $0$ or $1$ and which has no three consecutive $1$s.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Theorem 16 (`jis-2025-25.5.4-thm-16`). -/
public theorem tribonacciCanonizationRun_terminates (w : List ℕ) (hw : ∃ d ∈ w, 2 ≤ d)
    (k : ℕ) (hk : 3 * tribonacciImproperWeight w ≤ k) :
    ∃ n v, tribonacciCanonizationRun n (w ++ List.replicate k 0) = some v ∧
      (∀ d ∈ v, d ≤ 1) ∧ ¬ [1, 1, 1] <:+: v := by
  obtain ⟨L, h⟩ := initial_room w hw k hk
  exact finish L _ h

end MetaMathlibExt
