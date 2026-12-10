/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.DepthFirst
public import Mathlib.Tactic

/-! # Closest Typed Worklist -/

@[expose] public section

namespace Cslib.Complexity.DepthFirst.Typed

/- One deterministic local classification, before choosing a wire encoding. -/
inductive Outcome (α : Type*) where
  | yes
  | skip
  | children (xs : List α)

/- The pure left-to-right worklist semantics, recording the exact sequence of visited nodes. -/
inductive Visits {α : Type*} (classify : α → Outcome α) : List α → Bool → List α → Prop
  | empty : Visits classify [] false []
  | yes {x xs} : classify x = .yes → Visits classify (x :: xs) true [x]
  | skip {x xs ans log} : classify x = .skip → Visits classify xs ans log →
      Visits classify (x :: xs) ans (x :: log)
  | children {x xs cs ans log} : classify x = .children cs →
      Visits classify (cs ++ xs) ans log → Visits classify (x :: xs) ans (x :: log)

variable {α : Type*}

/- An upper bound on the visits remaining in a worklist. -/
def potential (b : ℕ) (rank : α → ℕ) (xs : List α) : ℕ :=
  (xs.map fun x => (b + 1) ^ rank x).sum

@[simp] lemma potential_nil (b : ℕ) (rank : α → ℕ) : potential b rank [] = 0 := rfl

@[simp] lemma potential_cons (b : ℕ) (rank : α → ℕ) (x : α) (xs : List α) :
    potential b rank (x :: xs) = (b + 1) ^ rank x + potential b rank xs := rfl

@[simp] lemma potential_append (b : ℕ) (rank : α → ℕ) (xs ys : List α) :
    potential b rank (xs ++ ys) = potential b rank xs + potential b rank ys := by
  simp [potential]

private lemma potential_le (b : ℕ) (rank : α → ℕ) (r : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, rank x ≤ r) : potential b rank xs ≤ xs.length * (b + 1) ^ r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [potential_cons, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (h x List.mem_cons_self))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) |>.trans (by rw [Nat.add_comm])

private lemma child_potential_le {b : ℕ} {rank : α → ℕ} {x : α} {cs : List α}
    (hlen : cs.length ≤ b) (hdown : ∀ c ∈ cs, rank c < rank x) :
    potential b rank cs + 1 ≤ (b + 1) ^ rank x := by
  cases hr : rank x with
  | zero =>
    cases cs with
    | nil => simp
    | cons c cs => have h := hdown c List.mem_cons_self; omega
  | succ r =>
    have hp := potential_le b rank r cs (fun c hc => by have h := hdown c hc; omega)
    have hw : 1 ≤ (b + 1) ^ r := Nat.pow_pos (by omega)
    calc
      _ ≤ b * (b + 1) ^ r + 1 := Nat.add_le_add_right (hp.trans (Nat.mul_le_mul_right _ hlen)) _
      _ ≤ b * (b + 1) ^ r + (b + 1) ^ r := Nat.add_le_add_left hw _
      _ = (b + 1) ^ (r + 1) := by rw [pow_succ]; ring

/- With bounded fanout and decreasing rank, a deterministic local classifier has a finite
worklist trace; the power sum charges one unit for each visited node, even at rank zero. -/
lemma exists_visits (classify : α → Outcome α) (value : α → Bool) (rank : α → ℕ) (b : ℕ)
    (hs : ∀ x, match classify x with
      | .yes => value x = true
      | .skip => value x = false
      | .children cs => value x = cs.any value)
    (hb : ∀ x cs, classify x = .children cs →
      cs.length ≤ b ∧ ∀ c ∈ cs, rank c < rank x) (xs : List α) :
    ∃ log, Visits classify xs (xs.any value) log ∧ log.length ≤ potential b rank xs := by
  generalize hq : potential b rank xs = q
  induction q using Nat.strong_induction_on generalizing xs with
  | ind q ih =>
    cases xs with
    | nil => exact ⟨[], .empty, by simp⟩
    | cons x xs =>
      simp only [potential_cons] at hq
      have hw : 1 ≤ (b + 1) ^ rank x := Nat.pow_pos (by omega)
      have he := hs x
      cases hx : classify x with
      | yes =>
        rw [hx] at he
        refine ⟨[x], ?_, by simp only [List.length_singleton]; omega⟩
        simpa only [List.any_cons, he, Bool.true_or] using (Visits.yes (xs := xs) hx)
      | skip =>
        rw [hx] at he
        have hlt : potential b rank xs < q := by omega
        obtain ⟨log, hlog, hle⟩ := ih _ hlt xs rfl
        refine ⟨x :: log, ?_, by simp only [List.length_cons]; omega⟩
        simpa only [List.any_cons, he, Bool.false_or] using (Visits.skip hx hlog)
      | children cs =>
        rw [hx] at he
        obtain ⟨hlen, hdown⟩ := hb x cs hx
        have hcap := child_potential_le hlen hdown
        have hlt : potential b rank (cs ++ xs) < q := by rw [potential_append]; omega
        obtain ⟨log, hlog, hle⟩ := ih _ hlt (cs ++ xs) rfl
        refine ⟨x :: log, ?_, ?_⟩
        · simpa only [List.any_append, List.any_cons, he] using (Visits.children hx hlog)
        · simp only [List.length_cons, potential_append] at *
          omega

/- Encode typed outcomes without changing the classification or successor order. -/
def encodeOutcome (enc : α → List Bool) : Outcome α → DepthFirst.Outcome
  | .yes => .yes
  | .skip => .skip
  | .children cs => .children (cs.map enc)

/- The wired visit relation need only realize the typed classifier at encoded nodes. -/
lemma Visits.to_wire_of_invariant {classify : α → Outcome α} (enc : α → List Bool)
    {visit : List Bool → DepthFirst.Outcome → Prop} {P C : ℕ} (good : α → Prop)
    (hvisit : ∀ x, good x → visit (enc x) (encodeOutcome enc (classify x)))
    (hP : ∀ x, good x → (enc x).length ≤ P)
    (hC : ∀ x cs, good x → classify x = .children cs → (frames (cs.map enc)).length ≤ C)
    (hchildren : ∀ x cs, good x → classify x = .children cs → ∀ c ∈ cs, good c)
    {xs : List α} {ans : Bool} {log : List α} (h : Visits classify xs ans log)
    (hxs : ∀ x ∈ xs, good x) : DepthFirst.Visits visit P C (xs.map enc) ans log.length := by
  induction h with
  | empty => exact .empty
  | @yes x xs hx =>
    have hg := hxs x List.mem_cons_self
    exact .yes (by simpa only [hx, encodeOutcome] using hvisit x hg) (hP x hg)
  | @skip x xs ans log hx _ ih =>
    have hg := hxs x List.mem_cons_self
    exact .skip (by simpa only [hx, encodeOutcome] using hvisit x hg) (hP x hg)
      (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
  | @children x xs cs ans log hx _ ih =>
    have hg := hxs x List.mem_cons_self
    have ht (y) (hy : y ∈ cs ++ xs) : good y :=
      (List.mem_append.mp hy).elim (hchildren x cs hg hx y)
        (fun htail => hxs y (List.mem_cons_of_mem _ htail))
    exact .children (by simpa only [hx, encodeOutcome] using hvisit x hg) (hP x hg)
      (hC x cs hg hx) (by simpa only [List.map_append] using ih ht)

/- A bound per payload and a bound on fanout imply a bound on the successor framing cost. -/
lemma frames_length_le (xs : List (List Bool)) (P : ℕ)
    (hP : ∀ x ∈ xs, x.length ≤ P) : (frames xs).length ≤ xs.length * (2 * P + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hP x List.mem_cons_self
    have ht := ih (fun z hz => hP z (List.mem_cons_of_mem _ hz))
    rw [frames_cons, List.length_append, MetaMathlibExt.BitstringEncoding.length_delimit,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/- For an invariant-preserving typed worklist, payload size and fanout suffice for the
wire-level visit derivation. No bound is needed at unreachable nodes. -/
lemma Visits.to_wire_bounded_fanout {classify : α → Outcome α} (enc : α → List Bool)
    {visit : List Bool → DepthFirst.Outcome → Prop} {P b : ℕ} (good : α → Prop)
    (hvisit : ∀ x, good x → visit (enc x) (encodeOutcome enc (classify x)))
    (hP : ∀ x, good x → (enc x).length ≤ P)
    (hchildren : ∀ x cs, good x → classify x = .children cs →
      cs.length ≤ b ∧ ∀ c ∈ cs, good c)
    {xs : List α} {ans : Bool} {log : List α} (h : Visits classify xs ans log)
    (hxs : ∀ x ∈ xs, good x) : DepthFirst.Visits visit P (b * (2 * P + 1)) (xs.map enc) ans
      log.length := by
  refine h.to_wire_of_invariant enc good hvisit hP ?_ (fun x cs hx he => (hchildren x cs hx he).2)
    hxs
  intro x cs hx he
  obtain ⟨hlen, hgood⟩ := hchildren x cs hx he
  refine (frames_length_le (cs.map enc) P ?_).trans (by
    rw [List.length_map]; exact Nat.mul_le_mul_right _ hlen)
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  exact hP a (hgood a ha)

/- The wired visit relation need only realize the typed classifier at encoded nodes. -/
lemma Visits.to_wire {classify : α → Outcome α} (enc : α → List Bool)
    {visit : List Bool → DepthFirst.Outcome → Prop} {P C : ℕ}
    (hvisit : ∀ x, visit (enc x) (encodeOutcome enc (classify x)))
    (hP : ∀ x, (enc x).length ≤ P)
    (hC : ∀ x cs, classify x = .children cs → (frames (cs.map enc)).length ≤ C)
    {xs : List α} {ans : Bool} {log : List α} (h : Visits classify xs ans log) :
    DepthFirst.Visits visit P C (xs.map enc) ans log.length :=
  h.to_wire_of_invariant enc (fun _ => True) (fun x _ => hvisit x) (fun x _ => hP x)
    (fun x cs _ => hC x cs) (by simp) (by simp)

end Cslib.Complexity.DepthFirst.Typed
