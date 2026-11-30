/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Parallel.WorkSpan
import Mathlib.Tactic

/-!
# Tests for the work-span model and Brent's greedy scheduling bound

Concrete behavior checks on small finite posets: antichain, chain,
diamond, and a non-greedy schedule rejected by `IsGreedy`.
-/

@[expose] public section

namespace Cslib.Parallel.WorkSpan.Tests

/-- A strictly increasing `ℕ`-list with all entries `≤ B` is short. -/
theorem natChain_length_le_aux (B : ℕ) : ∀ (m : List ℕ) (s : ℕ),
    (∀ x ∈ m, s ≤ x) → (∀ x ∈ m, x ≤ B) →
    List.IsChain (· < ·) m → m.length ≤ B + 1 - s := by
  intro m
  induction m with
  | nil => intro s _ _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro s hlo hhi hchain
    cases rest with
    | nil =>
      have ha1 := hlo a (by simp)
      have ha2 := hhi a (by simp)
      show 1 ≤ B + 1 - s
      omega
    | cons b rest' =>
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨hab, hbc⟩ := hchain
      have hblo : ∀ x ∈ b :: rest', b ≤ x := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · omega
        · exact le_of_lt (hbc.rel_cons hmem)
      have hbhi : ∀ x ∈ b :: rest', x ≤ B := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact hhi x (by simp)
        · exact hhi x (by simp [hmem])
      have hih := ih b hblo hbhi hbc
      have ha1 := hlo a (by simp)
      have ha2 := hhi a (by simp)
      have hbB := hbhi b (by simp)
      rw [List.length_cons]
      omega

namespace Antichain

inductive Task : Type
  | t0 | t1 | t2 | t3 | t4
  deriving DecidableEq

instance : LT Task := ⟨fun _ _ => False⟩

instance : DecidableRel (· < · : Task → Task → Prop) :=
  fun _ _ => isFalse (fun h => h)

instance : Fintype Task :=
  ⟨{.t0, .t1, .t2, .t3, .t4}, by intro x; cases x <;> simp⟩

instance : Nonempty Task := ⟨.t0⟩

instance : IsStrictOrder Task (· < ·) where
  irrefl _ h := h
  trans _ _ _ h _ := h

/-- Five independent tasks on two processors: rounds `0, 0, 1, 1, 2`. -/
def rd : Task → ℕ
  | .t0 => 0
  | .t1 => 0
  | .t2 => 1
  | .t3 => 1
  | .t4 => 2

/-- Same tasks, idling round `0` (all rounds `≥ 1`). -/
def rdIdle : Task → ℕ
  | .t0 => 1
  | .t1 => 1
  | .t2 => 2
  | .t3 => 2
  | .t4 => 3

theorem max_le : ∀ v : Task, rd v ≤ 2 := by decide

theorem load_eq_zero : ∀ r : ℕ, 2 < r → RoundLoad rd r = 0 := by
  intro r hr
  show (Finset.univ.filter (fun v : Task => rd v = r)).card = 0
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v
  rw [Finset.mem_filter]
  rintro ⟨-, heq⟩
  have heq' : rd v = r := heq
  have h1 := max_le v
  omega

theorem cap_le : ∀ r : ℕ, RoundLoad rd r ≤ 2 := by
  intro r
  by_cases hr : r ≤ 2
  · have hr0 : 0 ≤ r := Nat.zero_le r
    interval_cases r <;> decide
  · have h0 := load_eq_zero r (by omega)
    omega

theorem sched : IsSchedule rd := by
  intro u v huv
  exact False.elim huv

theorem greedy_all : ∀ r : ℕ, RoundLoad rd r < 2 → ∀ v : Task,
    r < rd v → ∃ u : Task, u < v ∧ r ≤ rd u := by
  intro r hlt
  by_cases hr : r ≤ 2
  · have hr0 : 0 ≤ r := Nat.zero_le r
    interval_cases r <;> revert hlt <;> decide
  · intro v hrv
    exfalso
    have h1 := max_le v
    omega

theorem isGreedy : IsGreedy 2 rd := ⟨sched, cap_le, greedy_all⟩

theorem spanBound : SpanBound (α := Task) 1 := by
  intro l hl
  cases l with
  | nil => exact Nat.zero_le 1
  | cons a as =>
    cases as with
    | nil =>
      show (1 : ℕ) ≤ 1
      omega
    | cons b rest =>
      rw [List.isChain_cons_cons] at hl
      exact False.elim hl.1

theorem makespan_eq : makespan rd = 3 := by decide

theorem card_eq : Fintype.card Task = 5 := by decide

theorem bound_via_greedy : makespan rd ≤ Fintype.card Task / 2 + 1 :=
  greedy_makespan_le (α := Task) 2 (by decide) rd isGreedy 1 spanBound

theorem bound_numeric : (3 : ℕ) ≤ 5 / 2 + 1 := by decide

theorem bound_exact : makespan rd = Fintype.card Task / 2 + 1 := by decide

theorem notGreedyIdle : ¬ IsGreedy 2 rdIdle := by
  intro h
  obtain ⟨_, _, hgreedy⟩ := h
  have h0 : RoundLoad rdIdle 0 = 0 := by decide
  have hcon := hgreedy 0 (by omega) .t0 (by decide)
  obtain ⟨u, huv, _⟩ := hcon
  exact huv

end Antichain

namespace Chain

inductive Task : Type
  | c0 | c1 | c2 | c3
  deriving DecidableEq

def toNat : Task → ℕ
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2
  | .c3 => 3

instance : LT Task := ⟨fun a b => toNat a < toNat b⟩

instance : DecidableRel (· < · : Task → Task → Prop) :=
  fun a b => inferInstanceAs (Decidable (toNat a < toNat b))

instance : Fintype Task :=
  ⟨{.c0, .c1, .c2, .c3}, by intro x; cases x <;> simp⟩

instance : Nonempty Task := ⟨.c0⟩

instance : IsStrictOrder Task (· < ·) where
  irrefl a := lt_irrefl (toNat a)
  trans a b c hab hbc :=
    lt_trans (show toNat a < toNat b from hab) (show toNat b < toNat c from hbc)

/-- Four tasks in a chain, task `i` at round `i`. -/
def rd : Task → ℕ := toNat

theorem max_le : ∀ v : Task, rd v ≤ 3 := by decide

theorem load_eq_zero : ∀ r : ℕ, 3 < r → RoundLoad rd r = 0 := by
  intro r hr
  show (Finset.univ.filter (fun v : Task => rd v = r)).card = 0
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v
  rw [Finset.mem_filter]
  rintro ⟨-, heq⟩
  have heq' : rd v = r := heq
  have h1 := max_le v
  omega

theorem cap_le : ∀ r : ℕ, RoundLoad rd r ≤ 3 := by
  intro r
  by_cases hr : r ≤ 3
  · have hr0 : 0 ≤ r := Nat.zero_le r
    interval_cases r <;> decide
  · have h0 := load_eq_zero r (by omega)
    omega

theorem sched : IsSchedule rd := by
  intro u v huv
  exact huv

theorem greedy_all : ∀ r : ℕ, RoundLoad rd r < 3 → ∀ v : Task,
    r < rd v → ∃ u : Task, u < v ∧ r ≤ rd u := by
  intro r hlt
  by_cases hr : r ≤ 3
  · have hr0 : 0 ≤ r := Nat.zero_le r
    interval_cases r <;> revert hlt <;> decide
  · intro v hrv
    exfalso
    have h1 := max_le v
    omega

theorem isGreedy : IsGreedy 3 rd := ⟨sched, cap_le, greedy_all⟩

theorem spanBound : SpanBound (α := Task) 4 := by
  intro l hl
  have hmapped : List.IsChain (· < ·) (List.map toNat l) :=
    List.isChain_map_of_isChain toNat (fun a b h => h) hl
  have hmem : ∀ x ∈ List.map toNat l, x ≤ 3 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact max_le v
  have hlo : ∀ x ∈ List.map toNat l, 0 ≤ x := fun x _ => Nat.zero_le x
  have hlen := natChain_length_le_aux 3 _ 0 hlo hmem hmapped
  rw [List.length_map] at hlen
  omega

theorem notSpan3 : ¬ SpanBound (α := Task) 3 := by
  intro h
  have hchain : List.IsChain (· < · : Task → Task → Prop)
      [.c0, .c1, .c2, .c3] := by decide
  have h4 := h _ hchain
  revert h4; decide

theorem makespan_eq : makespan rd = 4 := by decide

theorem card_eq : Fintype.card Task = 4 := by decide

theorem bound_via_greedy : (4 : ℕ) ≤ 4 / 3 + 4 := by
  have h := greedy_makespan_le (α := Task) 3 (by decide) rd isGreedy 4 spanBound
  rw [makespan_eq, card_eq] at h
  exact h

end Chain

namespace Diamond

inductive Task : Type
  | a | b | c | d
  deriving DecidableEq

def rank : Task → ℕ
  | .a => 0
  | .b => 1
  | .c => 1
  | .d => 2

instance : LT Task := ⟨fun x y => rank x < rank y⟩

instance : DecidableRel (· < · : Task → Task → Prop) :=
  fun x y => inferInstanceAs (Decidable (rank x < rank y))

instance : Fintype Task :=
  ⟨{.a, .b, .c, .d}, by intro x; cases x <;> simp⟩

instance : Nonempty Task := ⟨.a⟩

instance : IsStrictOrder Task (· < ·) where
  irrefl x := lt_irrefl (rank x)
  trans x y z hab hbc :=
    lt_trans (show rank x < rank y from hab) (show rank y < rank z from hbc)

/-- Diamond `a < b, c < d`: rounds `a@0, b@1, c@1, d@2`. -/
def rd : Task → ℕ := rank

theorem max_le : ∀ v : Task, rd v ≤ 2 := by decide

theorem load_eq_zero : ∀ r : ℕ, 2 < r → RoundLoad rd r = 0 := by
  intro r hr
  show (Finset.univ.filter (fun v : Task => rd v = r)).card = 0
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v
  rw [Finset.mem_filter]
  rintro ⟨-, heq⟩
  have heq' : rd v = r := heq
  have h1 := max_le v
  omega

theorem cap_le : ∀ r : ℕ, RoundLoad rd r ≤ 2 := by
  intro r
  by_cases hr : r ≤ 2
  · have hr0 : 0 ≤ r := Nat.zero_le r
    interval_cases r <;> decide
  · have h0 := load_eq_zero r (by omega)
    omega

theorem sched : IsSchedule rd := by
  intro u v huv
  exact huv

theorem greedy_all : ∀ r : ℕ, RoundLoad rd r < 2 → ∀ v : Task,
    r < rd v → ∃ u : Task, u < v ∧ r ≤ rd u := by
  intro r hlt
  by_cases hr : r ≤ 2
  · have hr0 : 0 ≤ r := Nat.zero_le r
    interval_cases r <;> revert hlt <;> decide
  · intro v hrv
    exfalso
    have h1 := max_le v
    omega

theorem isGreedy : IsGreedy 2 rd := ⟨sched, cap_le, greedy_all⟩

theorem spanBound : SpanBound (α := Task) 3 := by
  intro l hl
  have hmapped : List.IsChain (· < ·) (List.map rank l) :=
    List.isChain_map_of_isChain rank (fun x y h => h) hl
  have hmem : ∀ x ∈ List.map rank l, x ≤ 2 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact max_le v
  have hlo : ∀ x ∈ List.map rank l, 0 ≤ x := fun x _ => Nat.zero_le x
  have hlen := natChain_length_le_aux 2 _ 0 hlo hmem hmapped
  rw [List.length_map] at hlen
  omega

theorem makespan_eq : makespan rd = 3 := by decide

theorem card_eq : Fintype.card Task = 4 := by decide

theorem bound_via_greedy : (3 : ℕ) ≤ 4 / 2 + 3 := by
  have h := greedy_makespan_le (α := Task) 2 (by decide) rd isGreedy 3 spanBound
  rw [makespan_eq, card_eq] at h
  exact h

end Diamond

end Cslib.Parallel.WorkSpan.Tests
