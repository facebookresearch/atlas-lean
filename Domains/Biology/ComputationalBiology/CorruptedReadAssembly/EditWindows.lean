/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds

/-!
# Edit-distance windows of corrupted reads

Splitting an optimal edit script where its output reaches a given length gives the window lemmas
used for corrupted reads: fixed-length prefixes and suffixes of two words are within twice the
edit distance of the words, dropping a common prefix length does not increase it, and the keep
steps of an optimal script form a common sublist of length at least `|x| - ed (x, y)` whose
positions increase in both words. The lemmas are derived here.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Cslib.Algorithms.Lean

variable {α : Type*} [DecidableEq α]

private theorem transforms_nil' {source target : List α}
    (h : EditScript.Transforms ([] : EditScript α) source target) :
    source = [] ∧ target = [] := by
  cases source with
  | nil =>
    simp only [EditScript.Transforms, EditScript.apply?, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | cons a source => simp [EditScript.Transforms, EditScript.apply?] at h

private theorem transforms_keep' {a : α} {script : EditScript α} {source target : List α}
    (h : EditScript.Transforms (.keep a :: script) source target) :
    ∃ x y, source = a :: x ∧ target = a :: y ∧ script.Transforms x y := by
  cases source with
  | nil => simp [EditScript.Transforms, EditScript.apply?] at h
  | cons b x =>
    simp only [EditScript.Transforms, EditScript.apply?] at h
    split at h
    · rename_i hab
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨x, y, by rw [eq_of_beq hab], rfl, hy⟩
    · simp at h

private theorem transforms_delete' {a : α} {script : EditScript α} {source target : List α}
    (h : EditScript.Transforms (.delete a :: script) source target) :
    ∃ x, source = a :: x ∧ script.Transforms x target := by
  cases source with
  | nil => simp [EditScript.Transforms, EditScript.apply?] at h
  | cons b x =>
    simp only [EditScript.Transforms, EditScript.apply?] at h
    split at h
    · rename_i hab
      exact ⟨x, by rw [eq_of_beq hab], h⟩
    · simp at h

private theorem transforms_insert' {a : α} {script : EditScript α} {source target : List α}
    (h : EditScript.Transforms (.insert a :: script) source target) :
    ∃ y, target = a :: y ∧ script.Transforms source y := by
  simp only [EditScript.Transforms, EditScript.apply?] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨y, rfl, hy⟩

private theorem transforms_substitute' {a b : α} {script : EditScript α}
    {source target : List α}
    (h : EditScript.Transforms (.substitute a b :: script) source target) :
    ∃ x y, source = a :: x ∧ target = b :: y ∧ script.Transforms x y := by
  cases source with
  | nil => simp [EditScript.Transforms, EditScript.apply?] at h
  | cons c x =>
    simp only [EditScript.Transforms, EditScript.apply?] at h
    split at h
    · rename_i hac
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨x, y, by rw [eq_of_beq hac], rfl, hy⟩
    · simp at h

-- The kept letters of an edit script form a common sublist.
private theorem exists_common_sublist_of_transforms (script : EditScript α) :
    ∀ {u v : List α}, script.Transforms u v →
      ∃ w : List α, w.Sublist u ∧ w.Sublist v ∧ u.length ≤ w.length + script.cost := by
  induction script with
  | nil =>
    intro u v h
    obtain ⟨rfl, rfl⟩ := transforms_nil' h
    exact ⟨[], List.Sublist.slnil, List.Sublist.slnil, by simp⟩
  | cons step script ih =>
    intro u v h
    cases step with
    | keep a =>
      obtain ⟨x, y, rfl, rfl, hxy⟩ := transforms_keep' h
      obtain ⟨w, h1, h2, h3⟩ := ih hxy
      refine ⟨a :: w, h1.cons_cons a, h2.cons_cons a, ?_⟩
      simp only [List.length_cons, EditScript.cost, EditStep.cost]
      omega
    | delete a =>
      obtain ⟨x, rfl, hxy⟩ := transforms_delete' h
      obtain ⟨w, h1, h2, h3⟩ := ih hxy
      refine ⟨w, h1.cons a, h2, ?_⟩
      simp only [List.length_cons, EditScript.cost, EditStep.cost]
      omega
    | insert a =>
      obtain ⟨y, rfl, hxy⟩ := transforms_insert' h
      obtain ⟨w, h1, h2, h3⟩ := ih hxy
      refine ⟨w, h1, h2.cons a, ?_⟩
      simp only [EditScript.cost, EditStep.cost]
      omega
    | substitute a b =>
      obtain ⟨x, y, rfl, rfl, hxy⟩ := transforms_substitute' h
      obtain ⟨w, h1, h2, h3⟩ := ih hxy
      refine ⟨w, h1.cons a, h2.cons b, ?_⟩
      simp only [List.length_cons, EditScript.cost, EditStep.cost]
      omega

-- **Common sublist.** Two words have a common sublist of length at least
-- `|u| - ed u v`.
private theorem exists_common_sublist (u v : List α) :
    ∃ w : List α, w.Sublist u ∧ w.Sublist v ∧
      u.length ≤ w.length + (editDistance u v).ret.distance := by
  have h := exists_common_sublist_of_transforms _ (editDistance_script_applies u v)
  rwa [editDistance_script_cost] at h

-- `ed (a :: x) (b :: y) ≤ [a ≠ b] + ed x y`, and the one-sided versions.
private theorem ed_cons_cons_le (a b : α) (x y : List α) :
    (editDistance (a :: x) (b :: y)).ret.distance ≤
      (if a = b then 0 else 1) + (editDistance x y).ret.distance := by
  have h := editDistance_append_le [a] x [b] y
  simp only [List.singleton_append] at h
  refine h.trans (Nat.add_le_add_right ?_ _)
  split_ifs with hab
  · subst hab; rw [editDistance_self]
  · exact le_of_le_of_eq (editDistance_minimal [a] [b] [.substitute a b]
      (by simp [EditScript.Transforms, EditScript.apply?])) rfl

private theorem ed_cons_left_le (a : α) (x y : List α) :
    (editDistance (a :: x) y).ret.distance ≤ 1 + (editDistance x y).ret.distance := by
  have h := editDistance_append_le [a] x [] y
  simp only [List.singleton_append, List.nil_append, editDistance_nil_right,
    List.length_singleton] at h
  exact h

private theorem ed_cons_right_le (a : α) (x y : List α) :
    (editDistance x (a :: y)).ret.distance ≤ 1 + (editDistance x y).ret.distance := by
  rw [editDistance_comm, editDistance_comm x y]
  exact ed_cons_left_le a y x

-- Splitting a script where its output reaches length `k`.
private theorem exists_split_le_cost (script : EditScript α) :
    ∀ {x y : List α}, script.Transforms x y → ∀ k : ℕ, ∃ k',
      (editDistance (x.take k') (y.take k)).ret.distance +
        (editDistance (x.drop k') (y.drop k)).ret.distance ≤ script.cost := by
  induction script with
  | nil =>
    intro x y h k
    obtain ⟨rfl, rfl⟩ := transforms_nil' h
    exact ⟨0, by simp [editDistance_self]⟩
  | cons step script ih =>
    intro x y h k
    have hmin := editDistance_minimal x y _ h
    rcases k with _ | k
    · exact ⟨0, by simpa [editDistance_self] using hmin⟩
    cases step with
    | keep a =>
      obtain ⟨x, y, rfl, rfl, hxy⟩ := transforms_keep' h
      obtain ⟨k', hk'⟩ := ih hxy k
      refine ⟨k' + 1, ?_⟩
      have h1 := ed_cons_cons_le a a (x.take k') (y.take k)
      simp only [↓reduceIte, Nat.zero_add] at h1
      simp only [List.take_succ_cons, List.drop_succ_cons, EditScript.cost, EditStep.cost,
        Nat.zero_add]
      omega
    | delete a =>
      obtain ⟨x, rfl, hxy⟩ := transforms_delete' h
      obtain ⟨k', hk'⟩ := ih hxy (k + 1)
      refine ⟨k' + 1, ?_⟩
      have h1 := ed_cons_left_le a (x.take k') (y.take (k + 1))
      simp only [List.take_succ_cons, List.drop_succ_cons, EditScript.cost, EditStep.cost]
      omega
    | insert a =>
      obtain ⟨y, rfl, hxy⟩ := transforms_insert' h
      obtain ⟨k', hk'⟩ := ih hxy k
      refine ⟨k', ?_⟩
      have h1 := ed_cons_right_le a (x.take k') (y.take k)
      simp only [List.take_succ_cons, List.drop_succ_cons, EditScript.cost, EditStep.cost]
      omega
    | substitute a b =>
      obtain ⟨x, y, rfl, rfl, hxy⟩ := transforms_substitute' h
      obtain ⟨k', hk'⟩ := ih hxy k
      refine ⟨k' + 1, ?_⟩
      have h1 := ed_cons_cons_le a b (x.take k') (y.take k)
      have h2 : (if a = b then 0 else 1) ≤ 1 := by split_ifs <;> omega
      simp only [List.take_succ_cons, List.drop_succ_cons, EditScript.cost, EditStep.cost]
      omega

-- **Split lemma.** An optimal alignment of `x` with `y` restricts to `y.take k`.
private theorem exists_split_le (x y : List α) (k : ℕ) : ∃ k', k' ≤ x.length ∧
    (editDistance (x.take k') (y.take k)).ret.distance +
      (editDistance (x.drop k') (y.drop k)).ret.distance ≤
        (editDistance x y).ret.distance := by
  have h := exists_split_le_cost _ (editDistance_script_applies x y) k
  rw [editDistance_script_cost] at h
  obtain ⟨k', hk'⟩ := h
  rcases le_or_gt k' x.length with hle | hlt
  · exact ⟨k', hle, hk'⟩
  · refine ⟨x.length, le_refl _, ?_⟩
    rw [List.take_of_length_le hlt.le, List.drop_of_length_le hlt.le] at hk'
    rw [List.take_length, List.drop_length]
    exact hk'

-- Words sharing a prefix: `ed u (u ++ w) ≤ |w|`.
private theorem ed_append_right_le (u w : List α) :
    (editDistance u (u ++ w)).ret.distance ≤ w.length := by
  have h := editDistance_append_le u [] u w
  rwa [List.append_nil, editDistance_self, editDistance_nil_left, Nat.zero_add] at h

private theorem ed_take_take_le (x : List α) (a b : ℕ) :
    (editDistance (x.take a) (x.take b)).ret.distance ≤ Nat.dist a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [editDistance_comm, Nat.dist_comm]; exact this b a (by omega)
  have e : x.take b = x.take a ++ (x.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_cancel' hab]
  rw [e]
  refine (ed_append_right_le _ _).trans ?_
  simp only [List.length_take, List.length_drop, Nat.dist_eq_sub_of_le hab]
  omega

private theorem ed_drop_drop_le' (x : List α) (a b : ℕ) :
    (editDistance (x.drop a) (x.drop b)).ret.distance ≤ Nat.dist a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [editDistance_comm, Nat.dist_comm]; exact this b a (by omega)
  have e : x.drop a = (x.drop a).take (b - a) ++ x.drop b := by
    conv_lhs => rw [← List.take_append_drop (b - a) (x.drop a)]
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [e, editDistance_comm]
  have h := editDistance_append_le [] (x.drop b) ((x.drop a).take (b - a)) (x.drop b)
  rw [List.nil_append, editDistance_nil_left, editDistance_self, Nat.add_zero] at h
  refine h.trans ?_
  simp only [List.length_take, List.length_drop, Nat.dist_eq_sub_of_le hab]
  omega

-- **Prefix windows.** For `m ≤ |y|`, `ed (x.take m) (y.take m) ≤ 2 ed x y`.
private theorem ed_take_le_two_mul {x y : List α} {m : ℕ} (hy : m ≤ y.length) :
    (editDistance (x.take m) (y.take m)).ret.distance ≤ 2 * (editDistance x y).ret.distance := by
  obtain ⟨k', hk'x, hk'⟩ := exists_split_le x y m
  have hl := length_le_length_add_editDistance (y.take m) (x.take k')
  rw [editDistance_comm] at hl
  have hl' := length_le_length_add_editDistance (x.take k') (y.take m)
  simp only [List.length_take] at hl hl'
  have htri := editDistance_triangle (x.take m) (x.take k') (y.take m)
  have hpre := ed_take_take_le x m k'
  rw [Nat.dist] at hpre
  omega

-- **Dropping a common prefix length.** For `m ≤ |y|`,
-- `ed (x.drop m) (y.drop m) ≤ ed x y`.
private theorem ed_drop_le {x y : List α} {m : ℕ} (hy : m ≤ y.length) :
    (editDistance (x.drop m) (y.drop m)).ret.distance ≤ (editDistance x y).ret.distance := by
  obtain ⟨k', hk'x, hk'⟩ := exists_split_le x y m
  have hl := length_le_length_add_editDistance (y.take m) (x.take k')
  rw [editDistance_comm] at hl
  have hl' := length_le_length_add_editDistance (x.take k') (y.take m)
  simp only [List.length_take] at hl hl'
  have htri := editDistance_triangle (x.drop m) (x.drop k') (y.drop m)
  have hpre := ed_drop_drop_le' x m k'
  rw [Nat.dist] at hpre
  omega

-- **Suffix windows.** For `m ≤ |y|`,
-- `ed (x.drop (|x| - m)) (y.drop (|y| - m)) ≤ 2 ed x y`.
private theorem ed_dropLength_le_two_mul {x y : List α} {m : ℕ} (hy : m ≤ y.length) :
    (editDistance (x.drop (x.length - m)) (y.drop (y.length - m))).ret.distance ≤
      2 * (editDistance x y).ret.distance := by
  obtain ⟨k', hk'x, hk'⟩ := exists_split_le x y (y.length - m)
  have hl := length_le_length_add_editDistance (y.drop (y.length - m)) (x.drop k')
  rw [editDistance_comm] at hl
  have hl' := length_le_length_add_editDistance (x.drop k') (y.drop (y.length - m))
  simp only [List.length_drop] at hl hl'
  have htri := editDistance_triangle (x.drop (x.length - m)) (x.drop k')
    (y.drop (y.length - m))
  have hpre := ed_drop_drop_le' x (x.length - m) k'
  rw [Nat.dist] at hpre
  omega

-- Consecutive windows concatenate.
omit [DecidableEq α] in
private theorem extract_append_extract (X : List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    X.extract a b ++ X.extract b c = X.extract a c := by
  simp only [List.extract_eq_take_drop]
  have e : c - a = (b - a) + (c - b) := by omega
  rw [e, List.take_add, List.drop_drop, Nat.add_sub_cancel' hab]

-- Windows with a common end: `ed (X[u, w)) (X[v, w)) ≤ |u - v|`.
private theorem ed_extract_common_end_le (X : List α) (u v w : ℕ) :
    (editDistance (X.extract u w) (X.extract v w)).ret.distance ≤ Nat.dist u v := by
  simp only [List.extract_eq_take_drop, ← List.drop_take]
  exact ed_drop_drop_le' _ u v

-- Windows with a common start: `ed (X[u, v)) (X[u, w)) ≤ |v - w|`.
private theorem ed_extract_common_start_le (X : List α) {u v w : ℕ} (hv : u ≤ v) (hw : u ≤ w) :
    (editDistance (X.extract u v) (X.extract u w)).ret.distance ≤ Nat.dist v w := by
  simp only [List.extract_eq_take_drop]
  refine (ed_take_take_le _ _ _).trans ?_
  simp only [Nat.dist]
  omega

omit [DecidableEq α] in
private theorem length_extract_of_le {X : List α} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ X.length) :
    (X.extract a b).length = b - a := by
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

-- Windows of a read `R = X[t, t + L)`.
omit [DecidableEq α] in
private theorem take_extract (X : List α) {t L m : ℕ} (hm : m ≤ L) :
    (X.extract t (t + L)).take m = X.extract t (t + m) := by
  simp only [List.extract_eq_take_drop, List.take_take, Nat.add_sub_cancel_left]
  rw [Nat.min_eq_left hm]

omit [DecidableEq α] in
private theorem drop_extract (X : List α) {t L m : ℕ} (hm : m ≤ L) :
    (X.extract t (t + L)).drop m = X.extract (t + m) (t + L) := by
  simp only [List.extract_eq_take_drop, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
  congr 1
  omega

-- The source and target positions of the keep steps of an edit script, from `(i, j)`.
private def keepPairs : EditScript α → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | .keep _ :: s, i, j => (i, j) :: keepPairs s (i + 1) (j + 1)
  | .delete _ :: s, i, j => keepPairs s (i + 1) j
  | .insert _ :: s, i, j => keepPairs s i (j + 1)
  | .substitute _ _ :: s, i, j => keepPairs s (i + 1) (j + 1)

-- **Keep steps.** The keep steps of a script from `x` to `y` number at least `|x| - cost`,
-- match equal letters, increase in both coordinates, and each splits the script into parts
-- whose length differences add up to at most the cost.
private theorem keepPairs_spec (s : EditScript α) :
    ∀ {x y : List α} (i j : ℕ), s.Transforms x y →
      x.length ≤ (keepPairs s i j).length + s.cost ∧
      (∀ pr ∈ keepPairs s i j, i ≤ pr.1 ∧ pr.1 < i + x.length ∧ j ≤ pr.2 ∧
        pr.2 < j + y.length ∧ x[pr.1 - i]? = y[pr.2 - j]? ∧
        Nat.dist (pr.1 - i) (pr.2 - j) +
          Nat.dist (x.length - (pr.1 - i)) (y.length - (pr.2 - j)) ≤ s.cost) ∧
      (keepPairs s i j).Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) := by
  induction s with
  | nil =>
    intro x y i j h
    obtain ⟨rfl, rfl⟩ := transforms_nil' h
    simp [keepPairs]
  | cons step s ih =>
    intro x y i j h
    cases step with
    | keep a =>
      obtain ⟨x, y, rfl, rfl, hxy⟩ := transforms_keep' h
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (j + 1) hxy
      have hmin' := editDistance_minimal x y _ hxy
      have hl1' := length_le_length_add_editDistance y x
      rw [editDistance_comm] at hl1'
      have hl2' := length_le_length_add_editDistance x y
      simp only [keepPairs, EditScript.cost, EditStep.cost, Nat.zero_add, List.length_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpr
        · simp only [Nat.sub_self, List.getElem?_cons_zero, Nat.sub_zero]
          refine ⟨le_refl _, by omega, le_refl _, by omega, trivial, ?_⟩
          simp only [Nat.dist]
          omega
        · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 pr hpr
          have e1 : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
          have e2 : pr.2 - j = (pr.2 - (j + 1)) + 1 := by omega
          refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
          · rw [e1, e2, List.getElem?_cons_succ, List.getElem?_cons_succ]
            exact a5
          · rw [e1, e2]
            simp only [Nat.dist] at a6 ⊢
            omega
      · refine List.Pairwise.cons ?_ h3
        intro pr hpr
        obtain ⟨a1, -, a3, -⟩ := h2 pr hpr
        omega
    | delete a =>
      obtain ⟨x, rfl, hxy⟩ := transforms_delete' h
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) j hxy
      simp only [keepPairs, EditScript.cost, EditStep.cost, List.length_cons]
      refine ⟨by omega, ?_, h3⟩
      intro pr hpr
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 pr hpr
      have e1 : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
      refine ⟨by omega, by omega, a3, a4, ?_, ?_⟩
      · rw [e1, List.getElem?_cons_succ]
        exact a5
      · rw [e1]
        simp only [Nat.dist] at a6 ⊢
        omega
    | insert a =>
      obtain ⟨y, rfl, hxy⟩ := transforms_insert' h
      obtain ⟨h1, h2, h3⟩ := ih i (j + 1) hxy
      simp only [keepPairs, EditScript.cost, EditStep.cost, List.length_cons]
      refine ⟨by omega, ?_, h3⟩
      intro pr hpr
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 pr hpr
      have e2 : pr.2 - j = (pr.2 - (j + 1)) + 1 := by omega
      refine ⟨a1, a2, by omega, by omega, ?_, ?_⟩
      · rw [e2, List.getElem?_cons_succ]
        exact a5
      · rw [e2]
        simp only [Nat.dist] at a6 ⊢
        omega
    | substitute a b =>
      obtain ⟨x, y, rfl, rfl, hxy⟩ := transforms_substitute' h
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (j + 1) hxy
      simp only [keepPairs, EditScript.cost, EditStep.cost, List.length_cons]
      refine ⟨by omega, ?_, h3⟩
      intro pr hpr
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 pr hpr
      have e1 : pr.1 - i = (pr.1 - (i + 1)) + 1 := by omega
      have e2 : pr.2 - j = (pr.2 - (j + 1)) + 1 := by omega
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [e1, e2, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact a5
      · rw [e1, e2]
        simp only [Nat.dist] at a6 ⊢
        omega

-- **Optimal keep steps.** For an optimal script from `x` to `y`.
private theorem exists_keepPairs (x y : List α) : ∃ ps : List (ℕ × ℕ),
    x.length ≤ ps.length + (editDistance x y).ret.distance ∧
    (∀ pr ∈ ps, pr.1 < x.length ∧ pr.2 < y.length ∧ x[pr.1]? = y[pr.2]? ∧
      Nat.dist pr.1 pr.2 + Nat.dist (x.length - pr.1) (y.length - pr.2) ≤
        (editDistance x y).ret.distance) ∧
    ps.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) := by
  obtain ⟨h1, h2, h3⟩ := keepPairs_spec _ 0 0 (editDistance_script_applies x y)
  rw [editDistance_script_cost] at h1 h2
  refine ⟨_, h1, fun pr hpr => ?_, h3⟩
  obtain ⟨-, a2, -, a4, a5, a6⟩ := h2 pr hpr
  simp only [Nat.sub_zero, Nat.zero_add] at a2 a4 a5 a6
  exact ⟨a2, a4, a5, a6⟩

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
