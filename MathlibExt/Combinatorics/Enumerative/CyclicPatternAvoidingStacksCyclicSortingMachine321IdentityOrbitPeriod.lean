/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CyclicPatternAvoidingStacks
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Function.Iterate
import MathlibExt.Combinatorics.Enumerative.CyclicSortingMachineSuperimpose

/-!
# Eventual periodicity of the identity under the cyclic sorting machine for `321`

For `n ≥ 4`, the identity orbit repeats after `(2 * n + 1) / 3` passes once the number of passes
is at least `(n - (2 * n + 1) / 3) / 2`.

Source: Alex Zhan and Stella Bie, *Cyclic-Pattern-Avoiding Stacks*, INTEGERS 26 (2026),
Article A15, Theorem 2.

The private stack-run lemmas are adapted from
`MathlibExt/Combinatorics/Enumerative/CyclicSortingMachineSuperimpose.lean`
in `facebookresearch/atlas-lean` at revision `7b5ff46ddeb4a8722890f87554d62c9a74887e75`.
-/

namespace MetaMathlibExt

private def popCount (bad : List ℕ → Prop) [DecidablePred bad] (x : ℕ) (st : List ℕ) : ℕ :=
  ((List.range (st.length + 1)).find? fun k => !decide (bad (x :: st.drop k))).getD st.length

private theorem popCount_cons (bad : List ℕ → Prop) [DecidablePred bad] (x y : ℕ)
    (st : List ℕ) :
    popCount bad x (y :: st) = if bad (x :: y :: st) then popCount bad x st + 1 else 0 := by
  unfold popCount
  rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_map]
  simp only [List.drop_zero, List.drop_succ_cons, Function.comp_def]
  split_ifs <;> simp_all

private theorem run_pop {bad : List ℕ → Prop} [DecidablePred bad] {x y : ℕ} {xs st : List ℕ}
    (hb : bad (x :: y :: st)) :
    restrictedStackSortAux bad (x :: xs) (y :: st) =
      y :: restrictedStackSortAux bad (x :: xs) st := by
  change (y :: st).take (popCount bad x (y :: st)) ++
      restrictedStackSortAux bad xs (x :: (y :: st).drop (popCount bad x (y :: st))) =
    y :: (st.take (popCount bad x st) ++
      restrictedStackSortAux bad xs (x :: st.drop (popCount bad x st)))
  simp [popCount_cons, hb]

private theorem run_push {bad : List ℕ → Prop} [DecidablePred bad] {x : ℕ} {xs st : List ℕ}
    (hg : ¬bad (x :: st)) :
    restrictedStackSortAux bad (x :: xs) st = restrictedStackSortAux bad xs (x :: st) := by
  have hz : popCount bad x st = 0 := by
    cases st with
    | nil => simp [popCount, List.range_succ_eq_map, hg]
    | cons y st => simp [popCount_cons, hg]
  change st.take (popCount bad x st) ++
    restrictedStackSortAux bad xs (x :: st.drop (popCount bad x st)) = _
  simp [hz]

private theorem run_nil {bad : List ℕ → Prop} [DecidablePred bad] (st : List ℕ) :
    restrictedStackSortAux bad [] st = st := rfl

private def cbad (st : List ℕ) : Prop :=
  ∃ p ∈ ([3, 2, 1] : List ℕ).cyclicPermutations, ContainsPatternSeq st p

private instance decidableCbad : DecidablePred cbad := fun st => by
  unfold cbad
  infer_instance

private def wbad (st : List ℕ) : Prop :=
  ContainsPatternSeq st [2, 1]

private instance decidableWbad : DecidablePred wbad := fun st => by
  unfold wbad
  infer_instance

local notation "runC" => restrictedStackSortAux cbad
local notation "runW" => restrictedStackSortAux wbad

private theorem rotations :
    ([3, 2, 1] : List ℕ).cyclicPermutations = [[3, 2, 1], [2, 1, 3], [1, 3, 2]] := by decide

private theorem cbad_of_sublist {s w : List ℕ} (h : s.Sublist w) (hs : cbad s) : cbad w := by
  obtain ⟨p, hp, t, ht, ho⟩ := hs
  exact ⟨p, hp, t, List.mem_sublists.mpr ((List.mem_sublists.mp ht).trans h), ho⟩

private theorem not_cbad_of_length_le {st : List ℕ} (h : st.length ≤ 2) : ¬cbad st := by
  rintro ⟨p, hp, s, hs, ho⟩
  have hlen := (List.mem_sublists.mp hs).length_le
  have hl := ho.1
  rw [rotations] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> simp at hl <;> omega

private theorem contains_three_iff (a b c : ℕ) {p : List ℕ} (hp : p.length = 3) :
    ContainsPatternSeq [a, b, c] p ↔ SameRelativeOrder [a, b, c] p := by
  constructor
  · rintro ⟨s, hs, ho⟩
    have hlen : s.length = [a, b, c].length := by rw [ho.1, hp]; rfl
    rwa [(List.mem_sublists.mp hs).eq_of_length hlen] at ho
  · exact fun ho => ⟨_, List.mem_sublists.mpr (List.Sublist.refl _), ho⟩

private theorem cbad_three (a b c : ℕ) :
    cbad [a, b, c] ↔ (b < a ∧ c < b) ∨ (b < a ∧ a < c) ∨ (a < c ∧ c < b) := by
  simp only [cbad, rotations, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  rw [contains_three_iff _ _ _ rfl, contains_three_iff _ _ _ rfl, contains_three_iff _ _ _ rfl]
  simp [SameRelativeOrder, Nat.forall_lt_succ_right]
  omega

private theorem contains_two_iff (a b : ℕ) {p : List ℕ} (hp : p.length = 2) :
    ContainsPatternSeq [a, b] p ↔ SameRelativeOrder [a, b] p := by
  constructor
  · rintro ⟨s, hs, ho⟩
    have hlen : s.length = [a, b].length := by rw [ho.1, hp]; rfl
    rwa [(List.mem_sublists.mp hs).eq_of_length hlen] at ho
  · exact fun ho => ⟨_, List.mem_sublists.mpr (List.Sublist.refl _), ho⟩

private theorem wbad_pair (a b : ℕ) : wbad [a, b] ↔ b < a := by
  rw [wbad, contains_two_iff _ _ rfl]
  simp [SameRelativeOrder, Nat.forall_lt_succ_right]
  omega

private theorem not_wbad_single (a : ℕ) : ¬wbad [a] := by
  rintro ⟨s, hs, ho⟩
  have := (List.mem_sublists.mp hs).length_le
  have := ho.1
  simp_all

private theorem wbad_cons_cons {a b : ℕ} (st : List ℕ) (h : b < a) : wbad (a :: b :: st) := by
  obtain ⟨s, hs, ho⟩ := (wbad_pair a b).mpr h
  refine ⟨s, List.mem_sublists.mpr ((List.mem_sublists.mp hs).trans ?_), ho⟩
  exact ((List.nil_sublist st).cons_cons b).cons_cons a

private theorem runC_run {b c : ℕ} (hbc : b < c) (l : ℕ) (ys : List ℕ) :
    runC (List.range' (c + 1) l ++ ys) [c, b] = List.range' c l ++ runC ys [c + l, b] := by
  induction l generalizing c with
  | zero => simp
  | succ l ih =>
    rw [List.range'_succ, List.cons_append,
      run_pop ((cbad_three _ _ _).mpr (Or.inl ⟨by omega, hbc⟩)),
      run_push (not_cbad_of_length_le (by simp)), ih (by omega), List.range'_succ]
    simp [Nat.add_right_comm, Nat.add_assoc]

private theorem runW_pop_all {w : ℕ} (zs : List ℕ) :
    ∀ {W : List ℕ}, (∀ x ∈ W, x < w) → runW (w :: zs) W = W ++ runW zs [w]
  | [], _ => run_push (not_wbad_single w)
  | x :: W, h => by
    rw [run_pop (wbad_cons_cons _ (h x (by simp))),
      runW_pop_all zs (fun y hy => h y (by simp [hy]))]
    rfl

private theorem runW_run (c l : ℕ) (zs : List ℕ) :
    runW (List.range' (c + 1) l ++ zs) [c] = List.range' c l ++ runW zs [c + l] := by
  induction l generalizing c with
  | zero => simp
  | succ l ih =>
    rw [List.range'_succ, List.cons_append, runW_pop_all _ (by simp), ih, List.range'_succ]
    simp [Nat.add_right_comm, Nat.add_assoc]

private theorem superimposePush_nil_left (b : List ℕ) : superimposePush [] b = b := by
  cases b <;> simp [superimposePush]

private theorem superimpose_nil_left (σ : List ℕ) : superimpose [] σ = σ := by
  simp [superimpose, superimposePush_nil_left]

private theorem superimpose_nil_right (σ : List ℕ) : superimpose σ [] = σ := by
  simp [superimpose, superimposePush]

private theorem superimpose_snoc (σ₁ σ₂ : List ℕ) (u v w : ℕ) :
    superimpose (σ₁ ++ [u, v]) (σ₂ ++ [w]) = superimpose σ₁ σ₂ ++ [u, v, w] := by
  simp [superimpose, superimposePush]

private theorem superimpose_single (u : ℕ) (σ : List ℕ) (w : ℕ) :
    superimpose [u] (σ ++ [w]) = σ ++ [u, w] := by
  simp [superimpose, superimposePush, superimposePush_nil_left]

private theorem runW_initial (c r : ℕ) (zs : List ℕ) :
    runW (List.range' c r ++ (c + r) :: zs) [] = List.range' c r ++ runW zs [c + r] := by
  rw [← List.singleton_append, ← List.append_assoc, ← List.range'_1_concat, List.range'_succ,
    List.cons_append, run_push (not_wbad_single c), runW_run]

private abbrev machine := cyclicSortingMachine [3, 2, 1]

private theorem identity_first {n : ℕ} (hn : 4 ≤ n) :
    machine (List.range' 1 n) = superimpose (List.range' 1 1) (List.range' 2 (n - 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  have hc : runC (List.range' 1 (r + 3)) [] = List.range' 2 (r + 1) ++ [r + 3, 1] := by
    rw [List.range'_succ, run_push (not_cbad_of_length_le (by simp)),
      List.range'_succ, run_push (not_cbad_of_length_le (by simp))]
    have h := runC_run (b := 1) (c := 2) (by omega) (r + 1) []
    simpa [run_nil, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  change runW (runC _ []) [] = _
  rw [hc, ← show 2 + (r + 1) = r + 3 by omega, runW_initial]
  rw [run_push (by rw [wbad_pair]; omega), run_nil]
  have hr : 2 + (r + 1) - 1 = r + 2 := by omega
  rw [hr, List.range'_1_concat (s := 2) (n := r + 1)]
  change _ = superimpose [1] (List.range' 2 (r + 1) ++ [2 + (r + 1)])
  rw [superimpose_single]

private theorem identity_iterate {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkc : k ≤ (2 * n + 1) / 3) :
    machine^[k] (List.range' 1 n) =
      superimpose (List.range' 1 k) (List.range' (k + 1) (n - k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simpa using identity_first hn
    · rw [Function.iterate_succ_apply', ih (by omega) (by omega)]
      have ht := cyclicSortingMachine_321_superimpose hn (by omega : 1 ≤ k) (by omega)
      simpa [machine, Nat.add_assoc, Nat.sub_sub] using ht

private theorem superimposePush_append (a b d : List ℕ) (h : a.length ≤ 2 * b.length) :
    superimposePush a (b ++ d) = superimposePush a b ++ d := by
  induction b generalizing a with
  | nil =>
    have ha : a = [] := by cases a <;> simp_all
    simp [ha, superimposePush_nil_left]
  | cons y b ih =>
    by_cases ha : a = []
    · simp [ha, superimposePush_nil_left]
    · have ht : (a.drop 2).length ≤ 2 * b.length := by
        simp only [List.length_drop, List.length_cons] at h ⊢
        omega
      simp [superimposePush, ha, ih _ ht, List.append_assoc]

private theorem superimpose_prefix (a p b : List ℕ) (h : a.length ≤ 2 * b.length) :
    superimpose a (p ++ b) = p ++ superimpose a b := by
  simp only [superimpose, List.reverse_append]
  rw [superimposePush_append _ _ _ (by simpa)]
  simp

private theorem superimpose_single_right (a : List ℕ) (h : ℕ) :
    superimpose a [h] = a ++ [h] := by
  unfold superimpose
  simp only [List.reverse_singleton, superimposePush]
  split_ifs with ha
  · have hz : a = [] := by simpa using congrArg List.reverse ha
    simp [hz]
  · simp only [List.take_append_drop, List.reverse_cons, List.reverse_reverse]

private theorem runC_above {b h : ℕ} (r : ℕ) (hh : b + r < h) (ys : List ℕ) :
    runC (List.range' b (r + 1) ++ h :: ys) [] =
      List.range' (b + 1) r ++ runC ys [h, b] := by
  cases r with
  | zero =>
    simp only [List.range'_succ, List.range'_zero, List.cons_append, List.nil_append]
    rw [run_push (not_cbad_of_length_le (by simp)),
      run_push (not_cbad_of_length_le (by simp))]
  | succ r =>
    rw [List.range'_succ, List.cons_append, run_push (not_cbad_of_length_le (by simp)),
      List.range'_succ, List.cons_append, run_push (not_cbad_of_length_le (by simp))]
    rw [runC_run (by omega), run_pop ((cbad_three _ _ _).mpr (Or.inl ⟨by omega, by omega⟩)),
      run_push (not_cbad_of_length_le (by simp))]
    change _ = List.range' (b + 1) (r + 1) ++ runC ys [h, b]
    rw [List.range'_1_concat]
    simp [Nat.add_assoc]

private theorem runC_block_above {b u h w : ℕ} (hbu : b < u) (huh : u + 1 < h)
    (hhw : h < w) (ys : List ℕ) :
    runC ([u, u + 1, w] ++ ys) [h, b] = [u, u + 1, h] ++ runC ys [w, b] := by
  have hb₁ : cbad [u + 1, u, h, b] := cbad_of_sublist
    (((List.nil_sublist [b]).cons_cons h).cons_cons u |>.cons_cons (u + 1))
    ((cbad_three _ _ _).mpr (Or.inr (Or.inl ⟨by omega, huh⟩)))
  have hb₂ : cbad [w, u + 1, h, b] := cbad_of_sublist
    (((List.Sublist.refl [b]).cons h).cons_cons (u + 1) |>.cons_cons w)
    ((cbad_three _ _ _).mpr (Or.inl ⟨by omega, by omega⟩))
  simp only [List.cons_append, List.nil_append]
  rw [run_push (by rw [cbad_three]; omega), run_pop hb₁,
    run_push (by rw [cbad_three]; omega), run_pop hb₂,
    run_pop ((cbad_three _ _ _).mpr (Or.inl ⟨hhw, by omega⟩)),
    run_push (not_cbad_of_length_le (by simp))]

private theorem range_two (b a : ℕ) (ha : 2 ≤ a) :
    List.range' b a = List.range' b (a - 2) ++ [b + a - 2, b + a - 1] := by
  have he : a = (a - 2) + 1 + 1 := by omega
  calc
    List.range' b a = List.range' b ((a - 2) + 1 + 1) := congrArg (List.range' b) he
    _ = _ := by
      rw [List.range'_1_concat, List.range'_1_concat, List.append_assoc, List.singleton_append]
      simp only [List.append_cancel_left_eq, List.cons.injEq, and_true]
      omega

private theorem runC_superimpose {b h a : ℕ} (k : ℕ) (ha : 2 * k + 1 ≤ a)
    (hh : b + a ≤ h) (ys : List ℕ) :
    runC (superimpose (List.range' b a) (List.range' h (k + 1)) ++ ys) [] =
      superimpose (List.range' (b + 1) (a - 1)) (List.range' h k) ++
        runC ys [h + k, b] := by
  induction k generalizing a ys with
  | zero =>
    rw [List.range'_succ, List.range'_zero]
    rw [superimpose_single_right, List.append_assoc, List.singleton_append]
    obtain ⟨r, rfl⟩ : ∃ r, a = r + 1 := ⟨a - 1, by omega⟩
    simpa [superimpose_nil_right] using runC_above r (by omega : b + r < h) ys
  | succ k ih =>
    have hI : superimpose (List.range' b a) (List.range' h (k + 1 + 1)) =
        superimpose (List.range' b (a - 2)) (List.range' h (k + 1)) ++
          [b + a - 2, b + a - 1, h + k + 1] := by
      rw [range_two b a (by omega), List.range'_1_concat (s := h), superimpose_snoc]
      simp only [Nat.add_assoc]
    rw [hI, List.append_assoc, ih (by omega) (by omega)]
    have hB := runC_block_above (b := b) (u := b + a - 2) (h := h + k)
      (w := h + k + 1) (by omega) (by omega) (by omega) ys
    rw [show b + a - 1 = b + a - 2 + 1 by omega, hB]
    have hO : superimpose (List.range' (b + 1) (a - 1)) (List.range' h (k + 1)) =
        superimpose (List.range' (b + 1) (a - 2 - 1)) (List.range' h k) ++
          [b + a - 2, b + a - 2 + 1, h + k] := by
      rw [range_two (b + 1) (a - 1) (by omega), List.range'_1_concat (s := h),
        superimpose_snoc]
      rw [show a - 1 - 2 = a - 2 - 1 by omega,
        show b + 1 + (a - 1) - 2 = b + a - 2 by omega,
        show b + 1 + (a - 1) - 1 = b + a - 2 + 1 by omega]
    rw [hO, List.append_assoc, Nat.add_assoc]

private theorem runW_above {h b : ℕ} (a : ℕ) (hh : b + a ≤ h) (ys : List ℕ) :
    runW (List.range' b a ++ h :: ys) [] = List.range' b a ++ runW ys [h] := by
  cases a with
  | zero =>
    simp only [List.range'_zero, List.nil_append]
    exact run_push (not_wbad_single _)
  | succ a =>
    rw [List.range'_succ, List.cons_append, run_push (not_wbad_single _), runW_run,
      runW_pop_all _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
    change _ = List.range' b (a + 1) ++ runW ys [h]
    rw [List.range'_1_concat]
    simp

private theorem runW_block_above {u h w : ℕ} (huh : u + 1 < h) (hhw : h < w)
    (ys : List ℕ) :
    runW ([u, u + 1, w] ++ ys) [h] = [u, u + 1, h] ++ runW ys [w] := by
  simp only [List.cons_append, List.nil_append]
  rw [run_push (by rw [wbad_pair]; omega), run_pop (wbad_cons_cons _ (by omega)),
    run_push (by rw [wbad_pair]; omega), runW_pop_all _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)]
  rfl

private theorem runW_superimpose {b h a : ℕ} (k : ℕ) (ha : 2 * k ≤ a)
    (hh : b + a ≤ h) (ys : List ℕ) :
    runW (superimpose (List.range' b a) (List.range' h (k + 1)) ++ ys) [] =
      superimpose (List.range' b a) (List.range' h k) ++ runW ys [h + k] := by
  induction k generalizing a ys with
  | zero =>
    rw [List.range'_succ, List.range'_zero, superimpose_single_right,
      List.append_assoc, List.singleton_append]
    simpa [superimpose_nil_right] using runW_above a hh ys
  | succ k ih =>
    have hI : superimpose (List.range' b a) (List.range' h (k + 1 + 1)) =
        superimpose (List.range' b (a - 2)) (List.range' h (k + 1)) ++
          [b + a - 2, b + a - 1, h + k + 1] := by
      rw [range_two b a (by omega), List.range'_1_concat (s := h), superimpose_snoc]
      simp only [Nat.add_assoc]
    rw [hI, List.append_assoc, ih (by omega) (by omega)]
    have hB := runW_block_above (u := b + a - 2) (h := h + k) (w := h + k + 1)
      (by omega) (by omega) ys
    rw [show b + a - 1 = b + a - 2 + 1 by omega, hB]
    have hO : superimpose (List.range' b a) (List.range' h (k + 1)) =
        superimpose (List.range' b (a - 2)) (List.range' h k) ++
          [b + a - 2, b + a - 2 + 1, h + k] := by
      rw [range_two b a (by omega), List.range'_1_concat (s := h), superimpose_snoc]
      rw [show b + a - 1 = b + a - 2 + 1 by omega]
    rw [hO, List.append_assoc, Nat.add_assoc]

private theorem machine_superimpose_prefix {b h a : ℕ} (q : ℕ) (ha : 2 * q + 3 ≤ a)
    (hh : b + a ≤ h) (ys : List ℕ) :
    machine (superimpose (List.range' b a) (List.range' h (q + 2)) ++ ys) =
      superimpose (List.range' (b + 1) (a - 1)) (List.range' h q) ++
        runW (runC ys [h + q + 1, b]) [h + q] := by
  change runW (runC _ []) [] = _
  rw [show q + 2 = q + 1 + 1 by omega, runC_superimpose (q + 1) (by omega) hh,
    runW_superimpose q (by omega) (by omega)]
  rw [Nat.add_assoc]

private theorem runC_initial_range (b r : ℕ) (ys : List ℕ) :
    runC (List.range' b (r + 2) ++ ys) [] =
      List.range' (b + 1) r ++ runC ys [b + r + 1, b] := by
  rw [List.range'_succ, List.cons_append, run_push (not_cbad_of_length_le (by simp)),
    List.range'_succ, List.cons_append, run_push (not_cbad_of_length_le (by simp))]
  have h := runC_run (b := b) (c := b + 1) (by omega) r ys
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem machine_suffix {n j : ℕ} (hn : 4 ≤ n) (hj : 3 * j + 3 ≤ n) :
    runW (runC (superimpose (List.range' 1 j)
      (List.range' (n - 2 * j + 1) (2 * j))) [n - 2 * j, j + 1]) [n - 2 * j - 1] =
      superimpose (List.range' 1 (j + 1)) (List.range' (n - 2 * j - 1) (2 * j + 2)) := by
  by_cases hz : j = 0
  · subst j
    simp only [Nat.mul_zero, Nat.sub_zero, List.range'_zero, superimpose_nil_left,
      run_nil, Nat.zero_add]
    rw [runW_pop_all _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
      run_push (by rw [wbad_pair]; omega), run_nil]
    rw [List.range'_succ, List.range'_succ, List.range'_zero]
    change _ = superimpose [1] ([n - 1] ++ [n - 1 + 1])
    rw [superimpose_single]
    simp [show n - 1 + 1 = n by omega]
  · have hj' : 1 ≤ j := by omega
    have hI : List.range' (j + 1) (n - j) =
        List.range' (j + 1) (n - 3 * j) ++ List.range' (n - 2 * j + 1) (2 * j) := by
      rw [show n - 2 * j + 1 = j + 1 + (n - 3 * j) by omega, List.range'_append_1]
      congr 1
      omega
    have hT : List.range' (j + 2) (n - j - 1) =
        List.range' (j + 2) (n - 3 * j - 3) ++
          List.range' (n - 2 * j - 1) (2 * j + 2) := by
      rw [show n - 2 * j - 1 = j + 2 + (n - 3 * j - 3) by omega,
        List.range'_append_1]
      congr 1
      omega
    have ht := cyclicSortingMachine_321_superimpose hn hj' (by omega)
    rw [hI, superimpose_prefix _ _ _ (by simp; omega),
      hT, superimpose_prefix _ _ _ (by simp; omega)] at ht
    change runW (runC _ []) [] = _ at ht
    rw [show n - 3 * j = (n - 3 * j - 2) + 2 by omega, runC_initial_range,
      show j + 1 + (n - 3 * j - 2) + 1 = n - 2 * j by omega,
      show j + 1 + 1 = j + 2 by omega] at ht
    have he : List.range' (j + 2) (n - 3 * j - 2) =
        List.range' (j + 2) (n - 3 * j - 3) ++ [n - 2 * j - 1] := by
      rw [show n - 3 * j - 2 = (n - 3 * j - 3) + 1 by omega, List.range'_1_concat]
      congr 2
      omega
    rw [he, List.append_assoc, List.singleton_append,
      show n - 2 * j - 1 = j + 2 + (n - 3 * j - 3) by omega, runW_initial] at ht
    have h := List.append_cancel_left ht
    simpa [show j + 2 + (n - 3 * j - 3) = n - 2 * j - 1 by omega] using h

private def returnState (n j : ℕ) : List ℕ :=
  let c := (2 * n + 1) / 3
  superimpose (List.range' (j + 1) (c - j)) (List.range' (c + 1) (n - c - 2 * j)) ++
    superimpose (List.range' 1 j) (List.range' (n - 2 * j + 1) (2 * j))

private theorem returnState_step {n j : ℕ} (hn : 4 ≤ n)
    (hj : j < (n - (2 * n + 1) / 3) / 2) :
    machine (returnState n j) = returnState n (j + 1) := by
  let c := (2 * n + 1) / 3
  let q := n - c - 2 * j - 2
  have hc : 3 * c ≤ 2 * n + 1 ∧ 2 * n + 1 < 3 * c + 3 := by omega
  have he : n - c - 2 * j = q + 2 := by omega
  change machine (superimpose (List.range' (j + 1) (c - j))
    (List.range' (c + 1) (n - c - 2 * j)) ++
    superimpose (List.range' 1 j) (List.range' (n - 2 * j + 1) (2 * j))) = _
  rw [he, machine_superimpose_prefix q (by omega) (by omega),
    show c + 1 + q + 1 = n - 2 * j by omega,
    show c + 1 + q = n - 2 * j - 1 by omega, machine_suffix hn (by omega)]
  change _ = superimpose (List.range' (j + 1 + 1) (c - (j + 1)))
    (List.range' (c + 1) (n - c - 2 * (j + 1))) ++
    superimpose (List.range' 1 (j + 1))
      (List.range' (n - 2 * (j + 1) + 1) (2 * (j + 1)))
  rw [show c - j - 1 = c - (j + 1) by omega,
    show q = n - c - 2 * (j + 1) by omega,
    show n - 2 * j - 1 = n - 2 * (j + 1) + 1 by omega,
    show 2 * j + 2 = 2 * (j + 1) by omega]

private theorem returnState_threshold {n : ℕ} (hn : 4 ≤ n) :
    returnState n ((n - (2 * n + 1) / 3) / 2) =
      superimpose (List.range' 1 ((n - (2 * n + 1) / 3) / 2))
        (List.range' ((n - (2 * n + 1) / 3) / 2 + 1)
          (n - (n - (2 * n + 1) / 3) / 2)) := by
  let c := (2 * n + 1) / 3
  let t := (n - c) / 2
  have hc : 3 * c ≤ 2 * n + 1 ∧ 2 * n + 1 < 3 * c + 3 := by omega
  have hr : n - c - 2 * t = 0 ∨ n - c - 2 * t = 1 := by omega
  have hA : superimpose (List.range' (t + 1) (c - t))
      (List.range' (c + 1) (n - c - 2 * t)) = List.range' (t + 1) (n - 3 * t) := by
    rcases hr with hr | hr
    · rw [hr, List.range'_zero, superimpose_nil_right]
      congr 1
      omega
    · rw [hr, List.range'_succ, List.range'_zero, superimpose_single_right,
        show c + 1 = t + 1 + (c - t) by omega, ← List.range'_1_concat]
      congr 1
      omega
  have hI : List.range' (t + 1) (n - t) =
      List.range' (t + 1) (n - 3 * t) ++ List.range' (n - 2 * t + 1) (2 * t) := by
    rw [show n - 2 * t + 1 = t + 1 + (n - 3 * t) by omega, List.range'_append_1]
    congr 1
    omega
  change superimpose (List.range' (t + 1) (c - t))
    (List.range' (c + 1) (n - c - 2 * t)) ++
    superimpose (List.range' 1 t) (List.range' (n - 2 * t + 1) (2 * t)) =
    superimpose (List.range' 1 t) (List.range' (t + 1) (n - t))
  rw [hA, hI, superimpose_prefix _ _ _ (by simp; omega)]

private theorem identity_return_iterate {n j : ℕ} (hn : 4 ≤ n)
    (hj : j ≤ (n - (2 * n + 1) / 3) / 2) :
    machine^[(2 * n + 1) / 3 + j] (List.range' 1 n) = returnState n j := by
  induction j with
  | zero =>
    have h := identity_iterate (k := (2 * n + 1) / 3) hn (by omega) (by omega)
    simpa [returnState, superimpose_nil_left] using h
  | succ j ih =>
    rw [show (2 * n + 1) / 3 + (j + 1) = ((2 * n + 1) / 3 + j) + 1 by omega,
      Function.iterate_succ_apply', ih (by omega), returnState_step hn (by omega)]

private theorem identity_period_start {n : ℕ} (hn : 4 ≤ n) :
    machine^[(n - (2 * n + 1) / 3) / 2] (List.range' 1 n) =
      machine^[(n - (2 * n + 1) / 3) / 2 + (2 * n + 1) / 3] (List.range' 1 n) := by
  let c := (2 * n + 1) / 3
  let t := (n - c) / 2
  have hr := identity_return_iterate (j := t) hn (by omega)
  rw [returnState_threshold hn] at hr
  change machine^[c + t] (List.range' 1 n) =
    superimpose (List.range' 1 t) (List.range' (t + 1) (n - t)) at hr
  change machine^[t] (List.range' 1 n) = machine^[t + c] (List.range' 1 n)
  rw [Nat.add_comm t c, hr]
  by_cases ht : t = 0
  · simp [ht, superimpose_nil_left]
  · exact identity_iterate hn (by omega) (by omega)

/-- **Eventual periodicity of the identity under $SC_{[321]}$.** Let $n \ge 4$, let
$c = \lceil (2n-1)/3 \rceil$, and let $SC_{[321]}^k$ be the $k$-fold iterate of the cyclic
avoidance machine $SC_{[321]}$. For every natural number $m \ge \lceil (n-1-c)/2 \rceil$,
$SC_{[321]}^m(12 \cdots n) = SC_{[321]}^{m+c}(12 \cdots n)$.

Equivalently, $c = \lfloor (2n+1)/3 \rfloor$ and
$\lceil (n-1-c)/2 \rceil = \lfloor (n-c)/2 \rfloor$.

Source: Alex Zhan and Stella Bie, *Cyclic-Pattern-Avoiding Stacks*, INTEGERS 26 (2026),
Article A15, Theorem 2 (`integers-2026-A15-thm-2`). -/
public theorem cyclicSortingMachine_321_identity_orbit_period {n m : ℕ} (hn : 4 ≤ n)
    (hm : (n - (2 * n + 1) / 3) / 2 ≤ m) :
    (cyclicSortingMachine [3, 2, 1])^[m] (List.range' 1 n) =
      (cyclicSortingMachine [3, 2, 1])^[m + (2 * n + 1) / 3] (List.range' 1 n) := by
  let t := (n - (2 * n + 1) / 3) / 2
  have he : m = (m - t) + t := by omega
  change machine^[m] (List.range' 1 n) = machine^[m + (2 * n + 1) / 3] (List.range' 1 n)
  rw [he, Nat.add_assoc, Function.iterate_add_apply, Function.iterate_add_apply,
    identity_period_start hn]

end MetaMathlibExt
