/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# An oracle-only instance checker for graph isomorphism

For a positive answer, individualize vertices in turn by attaching leaves. The same decision
program answers the resulting uncolored graph queries; the checker verifies the permutation
it constructs. For a negative answer, compare the program's replies about a random relabeling
with the hidden choice of its source. Neither branch asks for an outside witness.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint draft of
8 January 2007, Definition 8.21, Example 8.22 and Theorem 8.23, pp. 162–163, with Exercise 8
on p. 167, <https://theory.cs.princeton.edu/complexity/book.pdf>. We specify the missing
permutation-recovery subroutine using polynomially enlarged graphs, not downward queries.
-/

public section

namespace ComplexityTheory.IsomorphismCheck

open Equiv Finset

private abbrev Table (X : Type*) := X → X → Bool
/-- **Finite graph adjacency tables.**
The Boolean entry at $(i,j)$ records adjacency on $n$ numbered vertices. The table can also have
asymmetric entries or loops.

Source: Arora and Barak, 8 January 2007 draft, Example 8.22, p. 163,
<https://theory.cs.princeton.edu/complexity/book.pdf>. We use labeled adjacency tables; no
symmetry property is needed by the checker. -/
abbrev Adjacency (n : ℕ) := Fin n → Fin n → Bool
/-- **One decision program for all finite graph sizes.**
Its return bit is true for an asserted isomorphism. The checker uses the same function on the input
pair and on enlarged graphs.

Source: Arora and Barak, 8 January 2007 draft, Definition 8.21 and Theorem 8.23, pp. 162–163,
<https://theory.cs.princeton.edu/complexity/book.pdf>. A deterministic program is modeled by
its oracle answers; internal running time is not charged to the checker. -/
abbrev Oracle := (n : ℕ) → Adjacency n → Adjacency n → Bool
private abbrev Pres {X Y : Type*} (a : Table X) (b : Table Y) (f : X → Y) :=
  ∀ i j, a i j = b (f i) (f j)
/-- **Isomorphism of Boolean adjacency tables.**
One vertex bijection must preserve all ordered pairs of adjacency entries, including nonedges.

Source: Arora and Barak, 8 January 2007 draft, §8.3, p. 150, and Theorem 8.23, p. 163,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the predicate the queried
program purports to decide. -/
abbrev Iso {X Y : Type*} (a : X → X → Bool) (b : Y → Y → Bool) :=
  ∃ e : X ≃ Y, ∀ i j, a i j = b (e i) (e j)

private def rename {X Y : Type*} (e : X ≃ Y) (a : Table X) : Table Y := fun i j ↦
  a (e.symm i) (e.symm j)

private theorem transported {X Y : Type*} (e : X ≃ Y) (a b : Table X) :
    Iso (rename e a) (rename e b) ↔ Iso a b := by
  constructor
  · rintro ⟨s, hs⟩; refine ⟨(e.trans s).trans e.symm, fun i j ↦ ?_⟩
    simpa [rename] using hs (e i) (e j)
  · rintro ⟨s, hs⟩; refine ⟨(e.symm.trans s).trans e, fun i j ↦ ?_⟩
    simpa [rename] using hs (e.symm i) (e.symm j)

private abbrev Expanded (n : ℕ) := Fin n ⊕ (Fin n × Fin (n + 2))
private def number (n : ℕ) : Expanded n ≃ Fin (n + n * (n + 2)) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

private def decorate {n : ℕ} (a : Adjacency n) (c : Fin n → ℕ) : Table (Expanded n)
  | .inl i, .inl j => a i j
  | .inl i, .inr (j, k) | .inr (j, k), .inl i => decide (i = j ∧ k.val < c i + 2)
  | .inr _, .inr _ => false

private def isCore {X : Type*} (a : Table X) (i : X) := ∃ j k, j ≠ k ∧ a i j ∧ a i k

private theorem core_iff {n : ℕ} (a : Adjacency n) (c : Fin n → ℕ) (x : Expanded n) :
    isCore (decorate a c) x ↔ ∃ i, x = .inl i := by
  cases x with
  | inl i =>
    simp only [Sum.inl.injEq, exists_eq', iff_true]; refine ⟨.inr (i, 0), .inr (i, 1), ?_, ?_, ?_⟩
    · intro h; have := congrArg (fun p : Fin n × Fin (n + 2) ↦ p.2.val) (Sum.inr.inj h)
      simp at this
    · simp [decorate]
    · simp [decorate]
  | inr p =>
    obtain ⟨i, j⟩ := p; simp only [reduceCtorEq, exists_false, iff_false]
    rintro ⟨x, y, hn, hx, hy⟩; cases x <;> cases y <;> simp_all [decorate]

private theorem kept {X Y : Type*} {a : Table X} {b : Table Y} (e : X ≃ Y) (he : Pres a b e)
    (x : X) : isCore a x ↔ isCore b (e x) := by
  constructor
  · rintro ⟨i, j, h, h1, h2⟩; exact ⟨e i, e j, e.injective.ne h, (he x i) ▸ h1, (he x j) ▸ h2⟩
  · rintro ⟨i, j, h, h1, h2⟩; refine ⟨e.symm i, e.symm j, e.symm.injective.ne h, ?_, ?_⟩
    · simpa [he x (e.symm i)] using h1
    · simpa [he x (e.symm j)] using h2

private def owner {n : ℕ} : Expanded n → Fin n := Sum.elim id Prod.fst

private theorem leaf_count {n : ℕ} (a : Adjacency n) (c : Fin n → ℕ)
    (hc : ∀ i, c i ≤ n) (i : Fin n) :
    Fintype.card {z : Expanded n // (¬ ∃ j, z = .inl j) ∧ decorate a c (.inl i) z} = c i + 2 := by
  classical
  let f : Fin (c i + 2) → {z : Expanded n // (¬ ∃ j, z = .inl j) ∧ decorate a c (.inl i) z} :=
    fun j ↦ ⟨.inr (i, ⟨j.val, by have := hc i; omega⟩), by simp [decorate, j.isLt]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro u v eq; apply Fin.ext
      exact congrArg (fun z : Expanded n ↦ Sum.elim (fun _ ↦ 0) (fun p ↦ p.2.val) z)
        (congrArg Subtype.val eq)
    · rintro ⟨z, hz⟩; cases z with
      | inl j => exact (hz.1 ⟨j, rfl⟩).elim
      | inr p => obtain ⟨j, k⟩ := p; have h := hz.2; simp only [decorate, decide_eq_true_eq] at h
                 obtain ⟨rfl, hl⟩ := h; exact ⟨⟨k.val, hl⟩, rfl⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f hbij)).symm

private theorem decoration {n : ℕ} (a b : Adjacency n) (c d : Fin n → ℕ)
    (hc : ∀ i, c i ≤ n) (hd : ∀ i, d i ≤ n) :
    Iso (decorate a c) (decorate b d) ↔ ∃ e : Perm (Fin n), Pres a b e ∧ ∀ i, c i = d (e i) := by
  classical
  constructor
  · rintro ⟨e, he⟩
    have core (z : Expanded n) : (∃ i, z = Sum.inl i) ↔ ∃ i, e z = Sum.inl i :=
      (core_iff a c z).symm.trans ((kept e he z).trans (core_iff b d _))
    let f (i : Fin n) := owner (e (.inl i))
    have hmap i : e (.inl i) = .inl (f i) := by
      obtain ⟨j, hj⟩ := (core (.inl i)).mp ⟨i, rfl⟩; simp [f, hj, owner]
    have hinj : Function.Injective f := by
      intro i j h; apply Sum.inl.inj (α := Fin n) (β := Fin n × Fin (n + 2)); apply e.injective
      rw [hmap, hmap, h]
    let s := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨s, (fun i j ↦ ?_), (fun i ↦ ?_)⟩
    · have h := he (.inl i) (.inl j); rw [hmap, hmap] at h; exact h
    · have equiv := e.subtypeEquiv (p := fun z ↦ (¬ ∃ j, z = .inl j) ∧
          decorate a c (.inl i) z = true)
        (q := fun z ↦ (¬ ∃ j, z = .inl j) ∧ decorate b d (.inl (f i)) z = true)
        (fun z ↦ by rw [core, he, hmap])
      have h := Fintype.card_congr equiv; rw [leaf_count a c hc, leaf_count b d hd] at h
      exact Nat.add_right_cancel h
  · rintro ⟨e, he, colors⟩
    refine ⟨e.sumCongr (e.prodCongr (Equiv.refl _)), ?_⟩
    rintro (i|⟨i, k⟩) (j|⟨j, l⟩) <;> simp [decorate, he, colors, e.injective.eq_iff]

private def tag {n : ℕ} (t : ℕ) (i : Fin n) := if i.val < t then i.val + 1 else 0

private def possible {n : ℕ} (a b : Adjacency n) (t : ℕ) (s : Perm (Fin n)) :=
  ∃ e : Perm (Fin n), Pres a b e ∧ ∀ i : Fin n, i.val < t → e i = s i

/-- **Simple graph inputs to the decision program.**
The table is loopless and symmetric. A program claimed correct on simple graphs need not be
correct on other inputs.

Source: Arora and Barak, 8 January 2007 draft, Example 8.22, p. 163,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This specifies the graph domain on
which completeness is required; the marked oracle queries stay in that domain. -/
abbrev Simple {X : Type*} (A : X → X → Bool) := (∀ x, A x x = false) ∧ ∀ x y, A x y = A y x

private theorem simple_rename {X Y : Type*} (e : X ≃ Y) {A : Table X} (h : Simple A) :
    Simple (rename e A) := ⟨fun _ ↦ h.1 _, fun _ _ ↦ h.2 _ _⟩

private theorem simple_decorate {n : ℕ} {A : Adjacency n} (h : Simple A) (c : Fin n → ℕ) :
    Simple (decorate A c) := by
  constructor
  · rintro (i|⟨j, k⟩)
    · exact h.1 i
    · rfl
  · rintro (i|⟨j, k⟩) (x|⟨y, z⟩) <;> first | rfl | exact h.2 _ _

private def ask {n : ℕ} (P : Oracle) (a b : Adjacency n) (t : ℕ) (s : Perm (Fin n)) :=
  P _ (rename (number n) (decorate a (tag t))) (rename (number n) (decorate b (tag t ∘ s.symm)))

private theorem ask_ok {n : ℕ} (P : Oracle)
    (ok : ∀ m A B, Simple A → Simple B → (P m A B = true ↔ Iso A B))
    {a b : Adjacency n} (ha : Simple a) (hb : Simple b) (t : ℕ) (s : Perm (Fin n)) :
    ask P a b t s = true ↔ possible a b t s := by
  rw [ask, ok _ _ _ (simple_rename _ (simple_decorate ha _))
    (simple_rename _ (simple_decorate hb _)), transported, decoration]; rotate_left
  · intro i; unfold tag; split <;> omega
  · intro i; simp only [Function.comp_apply, tag]; split <;> omega
  constructor
  · rintro ⟨e, h, hc⟩; refine ⟨e, h, fun i hi ↦ ?_⟩
    have he := hc i; simp only [tag, hi, ite_true, Function.comp_apply] at he
    split at he
    · apply s.symm.injective; rw [s.symm_apply_apply]; exact Fin.ext (by omega)
    · omega
  · rintro ⟨e, h, fix⟩; refine ⟨e, h, fun i ↦ ?_⟩
    change tag t i = tag t (s.symm (e i)); by_cases hi : i.val < t
    · rw [fix i hi, s.symm_apply_apply]
    · have hn : ¬(s.symm (e i)).val < t := by
        intro hv; have hh := fix (s.symm (e i)) hv
        rw [s.apply_symm_apply] at hh; exact hi ((e.injective hh) ▸ hv)
      simp [tag, hi, hn]

private def candidates {n : ℕ} (s : Perm (Fin n)) (i : Fin n) :=
  (List.finRange n).filter (fun j ↦ decide (i.val ≤ (s.symm j).val))

private def next {n : ℕ} (P : Oracle) (a b : Adjacency n) (i : Fin n) (s : Perm (Fin n)) :=
  let swapTo j := s.trans (Equiv.swap (s i) j)
  ((candidates s i).find? (fun j ↦ ask P a b (i.val + 1) (swapTo j))).map swapTo

private def recover {n : ℕ} (P : Oracle) (a b : Adjacency n) : ℕ → Option (Perm (Fin n))
  | 0 => some (Equiv.refl _)
  | t + 1 => do
    let s ← recover P a b t
    if ht : t < n then next P a b ⟨t, ht⟩ s else some s

private theorem recovered {n : ℕ} (P : Oracle)
    (ok : ∀ m A B, Simple A → Simple B → (P m A B = true ↔ Iso A B))
    {a b : Adjacency n} (ha : Simple a) (hb : Simple b) (iso : Iso a b) (t : ℕ) (ht : t ≤ n) :
    ∃ s, recover P a b t = some s ∧ possible a b t s := by
  induction t with
  | zero => obtain ⟨e, h⟩ := iso; exact ⟨_, rfl, e, h, by simp⟩
  | succ t ih =>
    let i : Fin n := ⟨t, by omega⟩
    obtain ⟨s, hs, e, h, fix⟩ := ih (by omega)
    let upd j := s.trans (Equiv.swap (s i) j)
    have good : possible a b (t + 1) (upd (e i)) := by
      refine ⟨e, h, fun j hj ↦ ?_⟩
      by_cases eq : j = i
      · subst j; simp [upd]
      · have hj' : j.val < t := by
          have : j.val ≠ i.val := fun v ↦ eq (Fin.ext v); dsimp [i] at this; omega
        have ef := fix j hj'; simp only [upd, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (s.injective.ne eq) (ef ▸ e.injective.ne eq), ef]
    let pred j := ask P a b (t + 1) (upd j)
    have hp : pred (e i) = true := (ask_ok P ok ha hb ..).mpr good
    have available : e i ∈ candidates s i := by
      apply List.mem_filter.mpr; refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
      by_contra! earlier
      have H := fix (s.symm (e i)) earlier
      rw [s.apply_symm_apply] at H
      exact earlier.ne (congrArg Fin.val (e.injective H))
    cases eq : (candidates s i).find? pred with
    | none => exact ((List.find?_eq_none.mp eq _ available) hp).elim
    | some j =>
      refine ⟨upd j, ?_, (ask_ok P ok ha hb _ (upd j)).mp
        (show pred j = true from List.find?_some eq)⟩
      rw [recover, hs]; change (if ht : t < n then next P a b ⟨t, ht⟩ s else some s) = _
      simp only [show t < n by omega, dite_true]
      change Option.map upd ((candidates s i).find? pred) = _
      rw [eq]; rfl

private def scan {X : Type*} (p : X → Bool) : List X → ℕ × Option X
  | [] => (0, none)
  | x :: xs => if p x then (1, some x) else let tail := scan p xs; (tail.1 + 1, tail.2)

private theorem scan_spec {X : Type*} (p : X → Bool) (xs : List X) :
    (scan p xs).1 ≤ xs.length ∧ (scan p xs).2 = xs.find? p := by
  induction xs with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons x xs ih => cases h : p x <;> simp [scan, List.find?, h, ih.1, ih.2]

private def runSearch {n : ℕ} (P : Oracle) (a b : Adjacency n) : ℕ → ℕ × Option (Perm (Fin n))
  | 0 => (0, some (Equiv.refl _))
  | t + 1 =>
    let old := runSearch P a b t
    match old.2 with
    | none => (old.1, none)
    | some s => if ht : t < n then
        let upd j := s.trans (Equiv.swap (s ⟨t, ht⟩) j)
        let trial := scan (fun j ↦ ask P a b (t + 1) (upd j)) (candidates s ⟨t, ht⟩)
        (old.1 + trial.1, trial.2.map upd)
      else (old.1, some s)

private theorem run_spec {n : ℕ} (P : Oracle) (a b : Adjacency n) (t : ℕ) :
    (runSearch P a b t).1 ≤ t * n ∧ (runSearch P a b t).2 = recover P a b t := by
  induction t with
  | zero => simp [runSearch, recover]
  | succ t ih =>
    obtain ⟨bound, spec⟩ := ih
    rw [runSearch, recover, ← spec]; cases e : (runSearch P a b t).2 with
    | none => simpa [Nat.succ_mul] using bound.trans (Nat.le_add_right (t * n) n)
    | some s =>
      by_cases ht : t < n
      · let upd j := s.trans (Equiv.swap (s ⟨t, ht⟩) j)
        let p j := ask P a b (t + 1) (upd j)
        have h := scan_spec p (candidates s ⟨t, ht⟩)
        have len : (candidates s ⟨t, ht⟩).length ≤ n :=
          List.length_filter_le .. |>.trans_eq List.length_finRange
        have limit := h.1.trans len
        simp only [ht, dite_true, next]
        exact ⟨(Nat.add_le_add bound limit).trans_eq (Nat.succ_mul t n).symm,
          congrArg (Option.map upd) h.2⟩
      · simp [ht, Nat.succ_mul]; omega

/-- **Search for an isomorphism and count the decision queries used.**
Return the number of calls actually made and the candidate permutation, if any. At each stage
try target vertices in label order, stopping at the first yes; a failed stage stops all later
queries. All calls are to the same uncolored decision oracle, on $n+n(n+2)$ vertices.

Source: Arora and Barak, 8 January 2007 draft, Example 8.22, p. 163, and Exercise 8, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source requires extracting a
permutation using oracle queries. The count and leaf-based prefix search are supplied here. -/
def search {n : ℕ} (P : Oracle) (a b : Adjacency n) : ℕ × Option (Perm (Fin n)) := runSearch P a b n

/-- **A correct decision program yields a witness with at most quadratically many calls.**
The $n^2$ query budget holds even if the program lies. For isomorphic simple graphs, a program
correct on all simple graphs returns an adjacency-preserving permutation. The checker can
validate that permutation without further oracle calls.

Source: Arora and Barak, 8 January 2007 draft, Theorem 8.23, p. 163, with Exercise 8, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the positive-branch search
requirement using ordinary larger graph instances rather than an extra certificate. -/
theorem search_spec {n : ℕ} (P : Oracle) (a b : Adjacency n) : (search P a b).1 ≤ n ^ 2 ∧
    (Simple a → Simple b → Iso a b →
      (∀ m A B, Simple A → Simple B → (P m A B = true ↔ Iso A B)) →
      ∃ s : Perm (Fin n), (search P a b).2 = some s ∧ ∀ i j, a i j = b (s i) (s j)) := by
  have h := run_spec P a b n
  refine ⟨by simpa [search, pow_two] using h.1, ?_⟩
  intro ha hb iso ok
  obtain ⟨s, ss, e, he, fix⟩ := recovered P ok ha hb iso n le_rfl
  have eq : e = s := Equiv.ext (fun i ↦ fix i i.isLt)
  subst e; exact ⟨s, h.2.trans ss, he⟩

/-- **Recover and check an isomorphism using only the decision program.**
At the next unassigned vertex try its possible images, asking the same oracle about two ordinary
adjacency tables with the prefix marked by pendant leaves. Keep the first extendible choice.
After at most $n^2$ such queries, check every adjacency entry against the resulting permutation.
No answer of a faulty oracle can make a nonisomorphic pair pass this branch.

Source: Arora and Barak, 8 January 2007 draft, Example 8.22 and Theorem 8.23, p. 163, and
Exercise 8, p. 167, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source calls for
obtaining a permutation from the program. The leaf-count encoding with $n+n(n+2)$ vertices
and the prefix-search implementation are supplied here; this is not a downward self-reduction. -/
def positiveCheck {n : ℕ} (P : Oracle) (a b : Adjacency n) : Bool :=
  match (search P a b).2 with
  | none => false
  | some s => decide (Pres a b s)

local notation "Seed" => fun n : ℕ ↦ Bool × Perm (Fin n)

private def roundCheck {n : ℕ} (P : Oracle) (a b : Adjacency n) (z : Seed n) :=
  let H := rename z.2 (if z.1 then b else a)
  (P n a H == !z.1) && (P n b H == z.1)

/-- **Instance checker with a deterministic witness search and private relabeling trials.**
Use the program's answer on the input pair to choose the branch. On a yes answer recover and
check a permutation. On a no answer, each independent trial relabels one uniformly chosen input
graph by a uniform permutation and checks both oracle replies against the hidden choice.
The tape contains $k$ pairs (bit, permutation); $k=0$ uses an empty conjunction on the no branch.

Source: Arora and Barak, 8 January 2007 draft, Example 8.22 and Theorem 8.23, p. 163,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Both branches use the same untrusted
decision program, including for the witness search. -/
def check {n : ℕ} (P : Oracle) (a b : Adjacency n) (k : ℕ) (z : Fin k → Seed n) : Bool :=
  if P n a b then positiveCheck P a b else decide (∀ i, roundCheck P a b (z i) = true)

private theorem transport_iff {n : ℕ} (a b : Adjacency n) (p : Perm (Fin n)) :
    Iso a (rename p b) ↔ Iso a b := by
  constructor
  · rintro ⟨e, h⟩; exact ⟨e.trans p.symm, h⟩
  · rintro ⟨e, h⟩; exact ⟨e.trans p, fun i j ↦ by simpa [rename] using h i j⟩

private theorem complete_no {n : ℕ} (P : Oracle)
    (ok : ∀ m A B, Simple A → Simple B → (P m A B = true ↔ Iso A B))
    {a b : Adjacency n} (ha : Simple a) (hb : Simple b) (h : ¬Iso a b) (z : Seed n) :
    roundCheck P a b z = true := by
  have nr : ¬Iso b a := by rintro ⟨e, he⟩; exact h ⟨e.symm, fun i j ↦ by
    simpa using (he (e.symm i) (e.symm j)).symm⟩
  have refl (g : Adjacency n) : Iso g g := ⟨Equiv.refl _, fun _ _ ↦ rfl⟩
  rcases z with ⟨s, p⟩; cases s
  · have hn : P n b (rename p a) = false := Bool.eq_false_iff.mpr
      (fun q ↦ nr ((transport_iff ..).mp ((ok _ _ _ hb (simple_rename _ ha)).mp q)))
    simp [roundCheck, hn, ok _ _ _ ha (simple_rename p ha), transport_iff, refl]
  · have hn : P n a (rename p b) = false := Bool.eq_false_iff.mpr
      (fun q ↦ h ((transport_iff ..).mp ((ok _ _ _ ha (simple_rename _ hb)).mp q)))
    simp [roundCheck, hn, ok _ _ _ hb (simple_rename p hb), transport_iff, refl]

private theorem half {n : ℕ} (P : Oracle) (a b : Adjacency n) (iso : Iso a b) :
    2 * (univ.filter (fun z : Seed n ↦ roundCheck P a b z)).card ≤ Fintype.card (Seed n) := by
  classical
  obtain ⟨e, he⟩ := iso
  let N := univ.filter (fun z : Seed n ↦ roundCheck P a b z)
  let forget (z : N) : Perm (Fin n) := if z.val.1 then e.trans z.val.2 else z.val.2
  have inj : Function.Injective forget := by
    rintro ⟨⟨s, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩ eq
    have hp' := (mem_filter.mp hp).2; have hq' := (mem_filter.mp hq).2
    have same (r : Perm (Fin n)) : rename (e.trans r) a = rename r b := by
      funext i j; simpa [rename] using he (e.symm (r.symm i)) (e.symm (r.symm j))
    apply Subtype.ext
    cases s <;> cases t <;> simp only [forget, Bool.false_eq_true, ite_false, ite_true] at eq
    · subst q; rfl
    · subst p; simp_all [roundCheck]
    · subst q; simp_all [roundCheck]
    · have pq : p = q := Equiv.ext (fun i ↦ by
        simpa using congrFun (congrArg DFunLike.coe eq) (e.symm i))
      subst q; rfl
  have hb := Fintype.card_le_of_injective forget inj
  rw [Fintype.card_coe] at hb
  simpa [N, Fintype.card_prod, Nat.mul_comm] using Nat.mul_le_mul_left 2 hb

/-- **Perfect completeness and instance soundness of the oracle-only checker.**
On simple graphs a decision program correct on all simple graphs passes on every tape. If the
input is answered incorrectly, at most $2^{-k}$ of the $k$-trial tapes pass; a false yes answer
never passes. No conclusion is demanded for a correct answer of a globally faulty program.
Graphs are finite Boolean adjacency tables on a common labeled vertex set. The count is over
uniform independent bits and uniform permutations; no independent-oracle-error assumption occurs.

Source: Arora and Barak, 8 January 2007 draft, Theorem 8.23 and Definition 8.21, pp. 162–163,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the two checker guarantees
in a finite decision-oracle model, not a bit-level running-time or permutation-sampling bound. -/
theorem guarantees {n : ℕ} (P : Oracle) (a b : Adjacency n) (k : ℕ) :
    (Simple a → Simple b → (∀ m A B, Simple A → Simple B → (P m A B = true ↔ Iso A B)) →
      ∀ z, check P a b k z = true) ∧
    ((¬ (P n a b = true ↔ Iso a b)) →
      2 ^ k * (univ.filter (fun z ↦ check P a b k z)).card ≤ (Fintype.card (Seed n)) ^ k) := by
  constructor
  · intro ha hb ok z; by_cases hy : P n a b = true
    · obtain ⟨s, hs, he⟩ := (search_spec P a b).2 ha hb ((ok _ _ _ ha hb).mp hy) ok
      simpa only [check, hy, ite_true, positiveCheck, hs, decide_eq_true_eq] using he
    · have no : ¬Iso a b := (ok _ _ _ ha hb).not.mp hy
      simp [check, hy, complete_no P ok ha hb no]
  · intro wrong; by_cases hy : P n a b = true
    · have no : ¬Iso a b := by tauto
      have fail : positiveCheck P a b = false := by
        unfold positiveCheck; cases eq : (search P a b).2 with
        | none => rfl
        | some s => have hn : ¬ Pres a b s := fun hh ↦ no ⟨s, hh⟩; simp [hn]
      simp [check, hy, fail]
    · have iso : Iso a b := by
        by_contra hh; exact wrong ⟨(fun h ↦ (hy h).elim), (fun h ↦ (hh h).elim)⟩
      let N := univ.filter (fun z : Seed n ↦ roundCheck P a b z)
      have eq : univ.filter (fun z ↦ check P a b k z) = Fintype.piFinset (fun _ : Fin k ↦ N) := by
        ext z; simp [check, hy, N]
      rw [eq, Fintype.card_piFinset_const, ← mul_pow]
      exact Nat.pow_le_pow_left (half P a b iso) _

end ComplexityTheory.IsomorphismCheck
